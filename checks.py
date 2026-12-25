"""Exact finite tests for monotone sliding. Use Python 3.9+ with assertions."""
from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from fractions import Fraction as F
from math import factorial

# Nominal coordinates in hundredths. Directions E N W S.
E, N, W, S = range(4)
V = ((1, 0), (0, 1), (-1, 0), (0, -1))


def shift(p, side, a=1, b=0):
    x, y = V[side]
    return p[0]+a*x-b*y, p[1]+a*y+b*x


def dist2(p, r):
    return (p[0]-r[0])**2 + (p[1]-r[1])**2


def near(points, size):
    """All nearby unordered pairs, possibly some farther ones too."""
    bins = defaultdict(list)
    for i, (x, y) in enumerate(points):
        u, v = x//size, y//size
        for a in range(u-1, u+2):
            for b in range(v-1, v+2):
                for j in bins.get((a, b), ()):
                    yield i, j
        bins[u, v].append(i)


def crosses(p, a, b):
    # Half-open horizontal ray test. No query is on an edge.
    if a[1] > b[1]:
        a, b = b, a
    return (a[1] <= p[1] < b[1] and
            (p[0]-a[0])*(b[1]-a[1]) < (p[1]-a[1])*(b[0]-a[0]))


class Geometry:
    """Bounds on free paths, independent of the intended walls and routes.

    An odd closed walk using links <= 400 obstructs a slide. If even
    links <= 401 give no odd walk, the slide is clear. See the paper.
    """
    def __init__(self, posts, pairs, h):
        self.m = len(pairs)
        self.p = [x for pair in pairs for x in pair] + list(posts)
        self.g = [[] for _ in self.p]
        for i, j in near(self.p, 401):
            if i < 2*self.m and i//2 == j//2:
                continue
            r = dist2(self.p[i], self.p[j])
            assert r >= 40000+h*h, (self.p[i], self.p[j], r)
            if r <= 401**2:
                self.g[i].append((j, r))
                self.g[j].append((i, r))
        assert all(dist2(a, b) == 4*h*h for a, b in pairs)

    def clear(self, mask, move):
        a, b = self.p[2*move:2*move+2]
        # Delete the mover and the vacant position of each other pair.
        skip = {2*i+1-((mask >> i) & 1) for i in range(self.m)}
        skip.update((2*move, 2*move+1))

        def consistent(limit):
            label = {}
            for root in range(len(self.p)):
                if root in skip or root in label:
                    continue
                todo = [root]
                label[root] = False
                while todo:
                    i = todo.pop()
                    x = self.p[i]
                    for j, r in self.g[i]:
                        if r > limit**2 or j in skip or (j in label and j < i):
                            continue
                        y = self.p[j]
                        bit = label[i] ^ crosses(a, x, y) ^ crosses(b, x, y)
                        if j not in label:
                            label[j] = bit
                            todo.append(j)
                        elif bit != label[j]:
                            return False
            return True
        if not consistent(400):
            return False
        assert consistent(401), ('inconclusive geometry', mask, move)
        return True


class Drawing:
    """p[room][direction] is P, D, or O (permanent opening).
    A reversed room uses a local clock opposite the physical order.
    """
    def __init__(self):
        self.p = defaultdict(dict)
        self.rev = set()
        self.gates = {}                   # north and east of each AND

    def put(self, c, side, kind):
        assert side not in self.p[c]
        self.p[c][side] = kind

    def wire(self, *corners):
        for a, b in zip(corners, corners[1:]):
            dx, dy = b[0]-a[0], b[1]-a[1]
            length = abs(dx)+abs(dy)
            assert length and dx*dy == 0 and (a in self.rev) == (b in self.rev)
            side = V.index((dx//length, dy//length))
            for _ in range(length):
                t = shift(a, side)
                self.put(a, side, 'D')
                self.put(t, side ^ 2, 'P')
                if a in self.rev:
                    self.rev.add(t)
                a = t

    def compile(self, h):
        self.posts, self.pairs, self.ids, self.conditions = set(), [], {}, []
        def post(x):
            assert x not in self.posts, x
            self.posts.add(x)

        for c, ports in self.p.items():
            o = (12000*c[0], 12000*c[1])
            if c in self.gates:
                top, east = self.gates[c]
                assert (top-east) % 2 and set(ports) == {top, east, top ^ 2}
                assert ports[top ^ 2] == 'D' and 'D' not in (ports[east], ports[top])
                def local(x, y):
                    return shift(shift(o, east, x), top, y)
                post(local(-150, 0))
                for sign in (1, -1):
                    for x, ys in ((-300, (300, 600, 900, 1200)),
                                  (300, (200, 530, 860, 1200)),
                                  (1500, (300, 600, 900, 1200))):
                        for y in ys:
                            post(local(x, sign*y))
                    for x in (600, 900, 1200):
                        post(local(x, sign*1200))
                self.ids[c, 'Q'] = len(self.pairs)
                ends = local(300-h, 0), local(300+h, 0)
                self.pairs.append(ends[::-1] if c in self.rev else ends)
            else:
                assert 2 <= len(ports) <= 3 and 0 < list(ports.values()).count('D') < len(ports)
                for side in range(4):
                    for j in range(-1200, 1200, 300):
                        if j or side not in ports:
                            post(shift(o, side, 1200, j))
            for side, kind in ports.items():
                t = shift(c, side)
                mid = shift(o, side, 6000)
                tip = 1500 if c in self.gates and side == self.gates[c][1] else 1200
                rail = ([(300, 300), (600, 300), (900, 300)] if kind == 'D'
                        else [(402, 202), (668, 300), (934, 300)])
                rail += [(k, 300) for k in range(1200, 6000-tip, 300)]
                for x, y in rail:
                    for sign in (1, -1):
                        post(shift(mid, side, -x, y*sign))
                if kind == 'O':
                    assert t not in self.p
                    continue
                other = self.p[t][side ^ 2]
                start = (kind == 'P') ^ (c in self.rev)
                assert start != ((other == 'P') ^ (t in self.rev))
                if not start:
                    continue
                for j in (-200, 200):
                    post(shift(mid, side, 0, j))
                self.ids[c, side] = self.ids[t, side ^ 2] = len(self.pairs)
                self.pairs.append((shift(mid, side, -h), shift(mid, side, h)))

        # Each test is (demand, clock direction, minimum, input bit mask).
        for c, ports in self.p.items():
            live = sum(1 << self.ids[c, k] for k in ports if ports[k] == 'P')
            free = list(ports.values()).count('O')
            backward = c in self.rev
            if c in self.gates:
                q = self.ids[c, 'Q']
                self.conditions.append((q, backward, 2-free, live))
                # Redundant for complete orders, essential for local tests
                # in doomed reversed prefixes. The top must still be open.
                top = self.gates[c][0]
                if ports[top] == 'P':
                    self.conditions.append((self.ids[c, top ^ 2], backward, 1,
                                            1 << self.ids[c, top]))
                minimum, live = 1, 1 << q
            else:
                minimum = 1-free
            for k in ports:
                if ports[k] == 'D':
                    self.conditions.append((self.ids[c, k], backward, minimum, live))
        return self

    def ok(self, mask, i):
        return all(bin(inputs & (~mask if rev else mask)).count('1') >= need
                   for j, rev, need, inputs in self.conditions if i == j)

    def geometry(self, h):
        self.compile(h)
        return Geometry(self.posts, self.pairs, h)

    def brute(self, h):
        # All orders grouped by their moved subset. Counts include all
        # active events, even pure relays. Posts can be inserted anywhere.
        oracle = self.geometry(h)
        ways = [1] + [0]*((1 << oracle.m)-1)
        tried = 0
        for mask, count in enumerate(ways):
            if not count:
                continue
            for i in range(oracle.m):
                if mask >> i & 1:
                    continue
                tried += 1
                yes = oracle.clear(mask, i)
                assert yes == self.ok(mask, i), (self.p, mask, i, yes)
                if yes:
                    ways[mask | (1 << i)] += count
        return tried, ways[-1]


def star(spec, gate=False, reverse=False):
    """Complete a room with feed relays and two-relay bridge sinks."""
    g = Drawing()
    c = (0, 0)
    if gate:
        g.gates[c] = N, E
    for side, k in enumerate(spec):
        if k == '-':
            continue
        g.put(c, side, k)
        t = V[side]
        if k == 'P':
            g.put(t, side ^ 2, 'D')
            g.put(t, side, 'O')
        if k == 'D':
            u = shift(t, side)
            g.put(t, side ^ 2, 'P')
            g.put(t, side, 'D')
            g.put(u, side ^ 2, 'D')
            g.put(u, side, 'O')
            g.rev.add(u)
    if reverse:
        g.rev = set(g.p)-g.rev
    return g


def loop(spec):
    g = Drawing()
    sites = [(0, 0), (1, 0), (1, 1), (0, 1)]
    for i, c in enumerate(sites):
        if spec[i] == 'R':
            g.rev.add(c)
        g.put(c, i, 'P' if c in g.rev else 'D')
        g.put(c, (i+1) % 4, 'D' if c in g.rev else 'P')
    return g


def local_tests(h):
    total = cases = 0
    # Relay, fork, OR and conjunction cases, including permanent plugs.
    for spec in ('PD--', 'P-D-', 'OD--', 'O-D-', 'PDD-', 'DPD-', 'PPD-',
                 'PDP-', 'OPD-', 'POD-', 'PDO-', 'ODD-', 'DOD-',
                 'PP-D', 'OP-D', 'PO-D', 'OO-D'):
        for rev in (False, True):
            g = star(spec, spec[2:] == '-D', rev)
            tries, ways = g.brute(h)
            assert ways
            cases += 1
            total += tries
    counts = []
    for pattern in ('FFFF', 'FFFR', 'FFRR', 'FRFR', 'RRRR'):
        g = loop(pattern)
        tries, ways = g.brute(h)
        # Physical dependencies form a directed cycle even with reversals.
        counts.append(ways)
        total += tries
        cases += 1
    assert not any(counts)
    # Two relay pairs sharing a P-P and feeding separate D-D events.
    g = Drawing()
    for s in (1, -1):
        c, t = (s, 0), (2*s, 0)
        d = E if s > 0 else W
        # Shift the negative half right one cell so its middle seam meets.
        if s < 0:
            c, t = (0, 0), (-1, 0)
        g.put(c, d ^ 2, 'P')
        g.put(c, d, 'D')
        g.put(t, d ^ 2, 'D')
        g.put(t, d, 'O')
        g.rev.add(t if s > 0 else c)
    tries, ways = g.brute(h)
    assert ways == 1
    cases += 1
    total += tries
    print('h =', F(h, 100), 'drawings', cases, 'transitions', total, 'ring orders', *counts)


def scaling():
    for h, k, floor in [(60, 3, '2.08'), (80, 4, '2.153'), (100, 3, '2.23'),
                        (100, 9, '2.23606797'), (100, 24, '2.23606797749978969640917')]:
        q = 1-F(1, 10**k)
        eta = (1-q)/10
        d = F(floor)
        H2 = 4+F(h, 100)**2
        assert d > 2 and (d/q+2*eta)**2 < H2
        assert q*(2+eta) < 2 < q*(F(401, 200)-eta)
        assert 0 < q*eta < 2*q*h/100 < F(h, 50)
        print('h =', F(h, 100), 'q = 1 - 10^(-%d)' % k, 'separation >', floor)


def build(n, clauses):
    """Construct both halves. Variable indices 1..n follow all clauses."""
    g = Drawing()
    m = len(clauses)
    assert n and m
    links = [(i, m+abs(lit)-1, 1 if lit > 0 else -1)
             for i, cl in enumerate(clauses) for lit in cl]
    assert all(1 <= len(cl) <= 3 and len(set(map(abs, cl))) == len(cl) for cl in clauses)
    assert all(m <= j < m+n for i, j, z in links)
    assert all(count <= 3 for count in Counter(j for i, j, z in links).values())
    for a, b, z in links:
        assert not any(a < c < b < d and z == w for c, d, w in links)
    leaves, signs = {}, {}

    def route(back, *xy):
        if back:
            g.rev.update(xy)
        g.wire(*xy)

    for i in range(n+m):
        var = i >= m
        x, s = 12*i, (-1 if var else 1)
        inp, out = (x-2*s, 0), (x+2*s, 0)
        if i in (0, m+n-1):
            g.put(inp, E if var else W, 'O')
        else:
            route(var, (x-10*s, 0), inp)
        for z in (1, -1):
            edges = sorted([e for e in links if i in e[:2] and e[2] == z], reverse=True)
            k = len(edges)
            if not var and not k:
                continue
            def loc(a, b):
                return (x+a, b*z)
            c = loc(0, 2)
            route(var, inp, loc(-2*s, 2), c, loc(2*s, 2), out)
            side = N if z == 1 else S
            g.gates[c] = (E if var else W), side
            if not k:
                g.put(c, side, 'O')
                continue
            root = c
            if var:
                signs[(i-m+1)*z] = c, side
                g.put(c, side, 'P')
                root = loc(0, 3)
                g.put(root, side ^ 2, 'P')

            def trunk(*pts):
                route(False, *(pts if var else pts[::-1]))
            if k == 1:
                tips = [root]
            else:
                f = loc(0, 5)
                trunk(root, f)
                if k == 2:
                    tips = [loc(-1, 5), loc(1, 5)]
                    for p in tips:
                        trunk(f, p)
                else:
                    u = loc(1, 7)
                    tips = [loc(-2, 5), loc(0, 7), loc(2, 7)]
                    trunk(f, tips[0])
                    trunk(f, loc(1, 5), u)
                    for p in tips[1:]:
                        trunk(u, p)
            for e, tip in zip(edges, tips):
                leaves[e, i] = tip

    def ends(e):
        return leaves[e, e[0]], leaves[e, e[1]]

    for height, e in enumerate(sorted(links, key=lambda e: ends(e)[1][0]-ends(e)[0][0]), 9):
        a, b = ends(e)
        y = e[2]*height
        route(False, b, (b[0], y), (a[0], y), a)
    x = 12*(m-1)
    l, r = (x+5, 0), (x+6, 0)
    route(False, (x+2, 0), l)
    route(True, (x+10, 0), r)
    g.put(l, E, 'D')
    g.put(r, W, 'D')
    return g, signs, (l, E)


def instance(n, clauses, h=F(1), d=F(223, 100)):
    """Yield actual (start, target) pairs, in radius-one units.

    Supply simplified clause lists in the signed, nonalternating order.
    Use fractions or integers for h and d. Requires assertions enabled.
    """
    if not __debug__:
        raise ValueError('Enable assertions.')
    h, d = F(h), F(d)
    if not F(3, 5) <= h <= 1 or d < 0 or d*d >= 4+h*h:
        raise ValueError('Parameters outside the lower-bound theorem')
    k = 3
    while True:
        q = 1-F(1, 10**k)
        eta = (1-q)/10
        if (max(2, d)/q+2*eta)**2 < 4+h*h:
            break
        k += 1
    g, _, _ = build(n, clauses)
    g.compile(h*100)

    def actual(p):
        return p[0]*q/100, p[1]*q/100

    for a, b in g.pairs:
        yield actual(a), actual(b)
    for p in sorted(g.posts):
        x, y = actual(p)
        yield (x, y), (x+eta*q, y)


def generated_example():
    d = F('2.23606797749978969640917')
    pairs = list(instance(1, [(1,)], d=d))
    assert len(pairs) == 5452
    ends = [p for pair in pairs for p in pair]
    lengths = {dist2(*pair) for pair in pairs}
    assert len(lengths) == 2 and 0 < min(lengths) < max(lengths) < 4
    # Check the actual rational foreign distances including both post states.
    # Bins of width three include every possible distance <= sqrt(5).
    minimum = min(dist2(ends[i], ends[j]) for i, j in near(ends, 3) if i//2 != j//2)
    assert d*d < minimum < 5
    print('generated', len(pairs), 'pairs at', str(d), 'lower bound')


def check_cuts(g, signs, bridge, clauses):
    """Enumerate every subset before the bridge, including inconsistent signs.
    Evaluate private events directly from the compiled port constraints.
    """
    shared = {k: g.ids[v] for k, v in signs.items()}
    pivot = g.ids[bridge]
    rules = [{}, {}]
    for i, rev, need, ins in g.conditions:
        rules[rev].setdefault(i, []).append((need, ins))
    assert set(rules[0]) & set(rules[1]) == {pivot}
    assert set(rules[0]) | set(rules[1]) == set(range(len(g.pairs)))-set(shared.values())

    def half(rev, early):
        tests = rules[rev]
        todo = set(tests)-{pivot}
        head = [j for k, j in shared.items() if (k in early) != rev]
        tail = [j for k, j in shared.items() if (k in early) == rev]
        def ready(i):
            return all(bin(mask & s).count('1') >= t for t, s in tests[i])
        prefix = head
        mask = sum(1 << j for j in head)
        for batch in (prefix, tail):
            mask |= sum(1 << j for j in batch)
            while True:
                enabled = sorted(i for i in todo if ready(i))
                if not enabled:
                    break
                todo.difference_update(enabled)
                batch.extend(enabled)
                mask |= sum(1 << i for i in enabled)
            if batch is prefix and not ready(pivot):
                return None
        assert not todo
        return prefix, tail

    wins = []
    for bits in product((False, True), repeat=len(shared)):
        early = {k for k, on in zip(shared, bits) if on}
        a, b = half(False, early), half(True, early)
        expect = (all(set(cl) & early for cl in clauses)
                  and all(-k not in early for k in early))
        assert bool(a and b) == expect
        if not expect:
            continue
        order = [*reversed(b[1]), *(i for i in a[0] if i not in shared.values()), pivot,
                 *reversed(b[0]), *(i for i in a[1] if i not in shared.values())]
        assert sorted(order) == list(range(len(g.pairs)))
        mask = 0
        for i in order:
            assert g.ok(mask, i)
            mask |= 1 << i
        wins.append(order)
    return wins


def formulas():
    for n, clauses in [(1, [(1,)]), (1, [(1,), (-1,)]),
                       (1, [(-1,), (-1,), (-1,)]),
                       (2, [(2, -1), (1,), (-1,)]),
                       (3, [(1, 2, 3), (-1, -2, -3)]),
                       (3, [(3, -1), (2, 3), (1, 2)])]:
        g, signs, b = build(n, clauses)
        h = 100 if n == 1 else 60
        oracle = g.geometry(h)
        wins = check_cuts(g, signs, b, clauses)
        sat = sum(all(any(values[abs(k)-1] == (k > 0) for k in cl)
                      for cl in clauses) for values in product((False, True), repeat=n))
        assert bool(wins) == bool(sat)
        print(clauses, 'cells', len(g.p), 'discs', len(g.posts)+oracle.m,
              'active', oracle.m, 'cuts', 2**len(signs), 'winning', len(wins), 'sat', sat)
        if len(clauses) == 1:
            mask = 0
            for i in wins[0]:
                assert oracle.clear(mask, i)
                mask |= 1 << i
            print('full geometric witness checked', oracle.m)


def sweep(pairs, limit, h, expected):
    """Explicitly try all orders and assignments, including the post discs."""
    n = len(pairs)
    a, b = zip(*pairs)
    radii = [dist2(p, r) for u, v in combinations(pairs, 2) for p in u for r in v]
    assert min(radii) >= limit and min(radii) > 4
    assert all(0 < dist2(x, y) < 4*h*h for x, y in pairs)
    identity = tuple(range(n))
    clear = {}
    wins = straight = 0
    for dest in permutations(identity):
        for order in permutations(identity):
            sites, direct = list(a), True
            for i in order:
                start, goal = sites[i], b[dest[i]]
                obs = tuple(sites[:i]+sites[i+1:])
                key = start, goal, obs
                if key not in clear:
                    clear[key] = exact_step(start, goal, obs)
                legal, flat = clear[key]
                if not legal:
                    break
                direct &= flat
                sites[i] = goal
            else:
                assert dest == identity
                wins += 1
                straight += direct
    assert (wins, straight) == expected
    return factorial(n)**2, wins, straight


def exact_step(a, b, obs):
    if any(dist2(x, b) < 4 for x in obs):
        return False, False
    assert all(dist2(x, p) > 4 for x in obs for p in (a, b))
    u, v = b[0]-a[0], b[1]-a[1]
    direct = True
    for x, y in obs:
        t = F((x-a[0])*u+(y-a[1])*v, u*u+v*v)
        if 0 < t < 1 and dist2((a[0]+u*t, a[1]+v*t), (x, y)) <= 4:
            direct = False
    if direct:
        return True, True
    # Enumerate binary potentials directly on the actual rational sites.
    constraints = []
    for i, j in combinations(range(len(obs)), 2):
        x, y = obs[i], obs[j]
        assert dist2(x, y) != 16
        if dist2(x, y) < 16:
            constraints.append((i, j, crosses(a, x, y) ^ crosses(b, x, y)))
    return any(all(z[i] ^ z[j] == c for i, j, c in constraints)
               for z in product((0, 1), repeat=len(obs))), False


def tiny():
    print('at equality', *sweep([((0, 0), (1, 0)), ((2, 2), (3, 2)),
                                 ((5, 3), (6, 3))], 5, 1, (6, 6)))
    for h, k, d in [(F(3, 5), 3, '2.08'), (F(4, 5), 4, '2.153'),
                    (F(1), 24, '2.23606797749978969640917')]:
        q = 1-F(1, 10**k)
        for door in (0, 1):
            pairs = [((-q*h, 0), (q*h, 0))]
            for x, y in [(0, 2), (0, -2), (-3, -2), (-3, 2)]:
                dy = F(1, 10) if door and (x, y) == (-3, 2) else 0
                pairs.append(((q*x, q*y), (q*(x+(1-q)/10), q*(y+dy))))
            print('cage', h, 'door', door, *sweep(pairs, F(d)**2, h, (60*door, 0)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    scaling()
    tiny()
    for h in (60, 80, 100):
        local_tests(h)
    formulas()
    generated_example()
