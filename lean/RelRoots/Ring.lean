import Lean
/-!
Commutative rings and a small reflective tactic `cring` that proves identities of
commutative rings by comparing normal forms. Lean's core library has no such tactic.
-/
namespace RelRoots

class One (R : Type) where
  one : R
instance (R : Type) [One R] : OfNat R (nat_lit 1) := ⟨One.one⟩

/-- Commutative rings. -/
class CRing (R : Type) extends Zero R, One R, Add R, Mul R, Neg R, Sub R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_neg : ∀ a : R, a + -a = 0
  sub_eq : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * 1 = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CRing
variable {R : Type} [CRing R]

/-- Powers with natural exponents. -/
def pw (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pw a n * a

/-- The image of a natural number. -/
def nc : Nat → R
  | 0 => 0
  | n + 1 => nc n + 1

/-- The image of an integer. -/
def ic : Int → R
  | .ofNat n => nc n
  | .negSucc n => -(nc (n + 1))

theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]
theorem one_mul (a : R) : 1 * a = a := by rw [mul_comm, mul_one]
theorem neg_add_self (a : R) : -a + a = 0 := by rw [add_comm, add_neg]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rwa [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at h2
theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a); rw [h, add_neg]
theorem neg_neg (a : R) : - -a = a := (neg_unique (neg_add_self a)).symm
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply neg_unique; rw [← add_mul, add_neg, zero_mul]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_zero : -(0 : R) = 0 := (neg_unique (add_zero 0)).symm
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  symm; apply neg_unique
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]

theorem nc_add (m n : Nat) : (nc (m + n) : R) = nc m + nc n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => show nc (m + n) + 1 = nc m + (nc n + 1); rw [ih, add_assoc]
theorem nc_mul (m n : Nat) : (nc (m * n) : R) = nc m * nc n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih =>
    show nc (m * (n + 1)) = nc m * (nc n + 1)
    rw [Nat.mul_succ, nc_add, ih, mul_add, mul_one]

theorem ic_subNatNat (m n : Nat) : (ic (Int.subNatNat m n) : R) = nc m + -nc n := by
  apply Int.subNatNat_elim m n (fun m n i => (ic i : R) = nc m + -nc n)
  · intro i n
    show nc i = nc (n + i) + -nc n
    rw [nc_add, add_comm (nc n), add_assoc, add_neg, add_zero]
  · intro i m
    show -(nc (i + 1)) = nc m + -nc (m + i + 1)
    rw [Nat.add_assoc, nc_add m, neg_add, ← add_assoc, add_neg, zero_add]

theorem ic_add (a b : Int) : (ic (a + b) : R) = ic a + ic b := by
  cases a <;> cases b
  · exact nc_add _ _
  · exact ic_subNatNat _ _
  · exact (ic_subNatNat _ _).trans (add_comm _ _)
  · rename_i m n
    show -(nc (m + n + 1 + 1)) = -nc (m + 1) + -nc (n + 1)
    rw [← neg_add, ← nc_add]; congr 2; omega

theorem ic_negOfNat (n : Nat) : (ic (Int.negOfNat n) : R) = -nc n := by
  cases n
  · exact neg_zero.symm
  · rfl
theorem ic_neg (a : Int) : (ic (-a) : R) = -ic a := by
  cases a
  · exact ic_negOfNat _
  · exact (neg_neg _).symm

theorem ic_mul (a b : Int) : (ic (a * b) : R) = ic a * ic b := by
  cases a <;> cases b
  · exact nc_mul _ _
  · rename_i m n
    show ic (Int.negOfNat (m * (n+1))) = nc m * -nc (n + 1)
    rw [ic_negOfNat, nc_mul, mul_neg]
  · rename_i m n
    show ic (Int.negOfNat ((m+1) * n)) = -nc (m+1) * nc n
    rw [ic_negOfNat, nc_mul, neg_mul]
  · rename_i m n
    show nc ((m+1) * (n+1)) = -nc (m+1) * -nc (n+1)
    rw [nc_mul, neg_mul, mul_neg, neg_neg]

theorem ic_one : (ic 1 : R) = 1 := zero_add 1
theorem ic_zero : (ic 0 : R) = 0 := rfl
theorem ic_sub (a b : Int) : (ic (a - b) : R) = ic a - ic b := by
  rw [Int.sub_eq_add_neg, ic_add, ic_neg, sub_eq]
theorem nc_eq_ic (n : Nat) : (nc n : R) = ic (n : Int) := rfl
end CRing

open CRing

/-! ### Reflection -/
namespace Refl

/-- Syntax of ring expressions. -/
inductive E where
  | var (i : Nat) | int (n : Int) | nat (n : Nat) | zero | one
  | add (a b : E) | mul (a b : E) | sub (a b : E) | neg (a : E) | pw (a : E) (n : Nat)

abbrev Mono := List Nat
abbrev Poly := List (Int × Mono)

def leMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => bif Nat.blt a b then .lt else bif Nat.blt b a then .gt else leMono s t

def insV (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: s => bif Nat.ble i j then i :: j :: s else j :: insV i s

def mulM (a b : Mono) : Mono := a.foldr insV b

def insM (c : Int) (m : Mono) : Poly → Poly
  | [] => [(c, m)]
  | (d, k) :: p => match leMono m k with
    | .lt => (c, m) :: (d, k) :: p
    | .eq => match c + d with
      | .ofNat 0 => p
      | e => (e, m) :: p
    | .gt => (d, k) :: insM c m p

def addP (p q : Poly) : Poly := p.foldr (fun t r => insM t.1 t.2 r) q
def mulT (c : Int) (m : Mono) (p : Poly) (r : Poly) : Poly :=
  p.foldr (fun t r => insM (c * t.1) (mulM m t.2) r) r
def mulP (p q : Poly) : Poly := p.foldr (fun t r => mulT t.1 t.2 q r) []
def negP (p : Poly) : Poly := p.map fun t => (-t.1, t.2)
def powP (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => mulP (powP p n) p

def constP (n : Int) : Poly := match n with
  | .ofNat 0 => []
  | n => [(n, [])]

def norm : E → Poly
  | .var i => [(1, [i])]
  | .int n => constP n
  | .nat n => constP (Int.ofNat n)
  | .zero => []
  | .one => [(1, [])]
  | .add a b => addP (norm a) (norm b)
  | .mul a b => mulP (norm a) (norm b)
  | .sub a b => addP (norm a) (negP (norm b))
  | .neg a => negP (norm a)
  | .pw a n => powP (norm a) n

variable {R : Type} [CRing R]

def ev (c : Nat → R) : E → R
  | .var i => c i
  | .int n => ic n
  | .nat n => nc n
  | .zero => 0
  | .one => 1
  | .add a b => ev c a + ev c b
  | .mul a b => ev c a * ev c b
  | .sub a b => ev c a - ev c b
  | .neg a => - ev c a
  | .pw a n => CRing.pw (ev c a) n

def evM (c : Nat → R) : Mono → R
  | [] => 1
  | i :: s => c i * evM c s
def evP (c : Nat → R) : Poly → R
  | [] => 0
  | t :: p => ic t.1 * evM c t.2 + evP c p

theorem leMono_eq : ∀ {a b : Mono}, leMono a b = .eq → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    unfold leMono at h
    cases h1 : Nat.blt a b <;> cases h2 : Nat.blt b a <;> simp [h1, h2] at h
    have := leMono_eq h
    have h1' : ¬ a < b := by intro hh; simp [Nat.blt_eq.mpr hh] at h1
    have h2' : ¬ b < a := by intro hh; simp [Nat.blt_eq.mpr hh] at h2
    have : a = b := by omega
    simp [*]

theorem ev_insV (c : Nat → R) (i : Nat) (s : Mono) : evM c (insV i s) = c i * evM c s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    unfold insV
    cases Nat.ble i j
    · show c j * evM c (insV i s) = _
      rw [ih]; exact mul_left_comm _ _ _
    · rfl

theorem ev_mulM (c : Nat → R) (a b : Mono) : evM c (mulM a b) = evM c a * evM c b := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons i a ih =>
    show evM c (insV i (mulM a b)) = c i * evM c a * evM c b
    rw [ev_insV, ih, mul_assoc]

theorem ev_insM (c : Nat → R) (a : Int) (m : Mono) (p : Poly) :
    evP c (insM a m p) = ic a * evM c m + evP c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨d, k⟩ := t
    unfold insM
    cases h : leMono m k
    · rfl
    · have hk := leMono_eq h
      subst hk
      have key : ic a * evM c m + (ic d * evM c m + evP c p) = ic (a + d) * evM c m + evP c p := by
        rw [ic_add, add_mul, add_assoc]
      show evP c (match a + d with | .ofNat 0 => p | e => (e, m) :: p) = _ + (ic d * evM c m + evP c p)
      rw [key]
      split
      · rename_i h0; rw [h0]
        show _ = (0 : R) * _ + _
        rw [zero_mul, zero_add]
      · rfl
    · show ic d * evM c k + evP c (insM a m p) = _ + (ic d * evM c k + evP c p)
      rw [ih, add_left_comm]

theorem ev_addP (c : Nat → R) (p q : Poly) : evP c (addP p q) = evP c p + evP c q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons t p ih =>
    show evP c (insM t.1 t.2 (addP p q)) = _ + evP c p + _
    rw [ev_insM, ih, add_assoc]

theorem ev_mulT (c : Nat → R) (a : Int) (m : Mono) (p r : Poly) :
    evP c (mulT a m p r) = ic a * evM c m * evP c p + evP c r := by
  induction p with
  | nil => show evP c r = _ * 0 + _; rw [mul_zero, zero_add]
  | cons t p ih =>
    show evP c (insM (a * t.1) (mulM m t.2) (mulT a m p r)) =
      ic a * evM c m * (ic t.1 * evM c t.2 + evP c p) + _
    rw [ev_insM, ih, ev_mulM, ic_mul, mul_add, ← add_assoc]
    congr 2
    rw [mul_assoc, mul_assoc, mul_left_comm (ic t.1)]

theorem ev_mulP (c : Nat → R) (p q : Poly) : evP c (mulP p q) = evP c p * evP c q := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons t p ih =>
    show evP c (mulT t.1 t.2 q (mulP p q)) = (_ + evP c p) * _
    rw [ev_mulT, ih, add_mul]

theorem ev_negP (c : Nat → R) (p : Poly) : evP c (negP p) = - evP c p := by
  induction p with
  | nil => exact neg_zero.symm
  | cons t p ih =>
    show ic (-t.1) * evM c t.2 + evP c (negP p) = -(_ + evP c p)
    rw [ih, ic_neg, neg_mul, neg_add]

theorem ev_powP (c : Nat → R) (p : Poly) (n : Nat) : evP c (powP p n) = CRing.pw (evP c p) n := by
  induction n with
  | zero => show ic 1 * 1 + 0 = _; rw [add_zero, mul_one, ic_one]; rfl
  | succ n ih => show evP c (mulP (powP p n) p) = _ * _; rw [ev_mulP, ih]

theorem ev_constP (c : Nat → R) (n : Int) : evP c (constP n) = ic n := by
  unfold constP
  split
  · rfl
  · show ic _ * 1 + 0 = _; rw [add_zero, mul_one]

theorem ev_norm (c : Nat → R) (e : E) : evP c (norm e) = ev c e := by
  induction e with
  | var i => show ic 1 * (c i * 1) + 0 = c i; rw [add_zero, mul_one, ic_one, one_mul]
  | int n => exact ev_constP c n
  | nat n => exact ev_constP c n
  | zero => rfl
  | one => show ic 1 * 1 + 0 = 1; rw [add_zero, mul_one, ic_one]
  | add a b iha ihb => show evP c (addP _ _) = _ + _; rw [ev_addP, iha, ihb]
  | mul a b iha ihb => show evP c (mulP _ _) = _ * _; rw [ev_mulP, iha, ihb]
  | sub a b iha ihb => show evP c (addP _ _) = _ - _; rw [ev_addP, ev_negP, iha, ihb, sub_eq]
  | neg a iha => show evP c (negP _) = - _; rw [ev_negP, iha]
  | pw a n iha => show evP c (powP _ _) = CRing.pw _ _; rw [ev_powP, iha]

theorem sound (c : Nat → R) (a b : E) (h : (norm (.sub a b)).isEmpty = true) : ev c a = ev c b := by
  have h1 := ev_norm c (.sub a b)
  rw [List.isEmpty_iff.mp h] at h1
  have h2 : (0 : R) = ev c a - ev c b := h1
  rw [sub_eq] at h2
  have h3 := neg_unique (h2.symm)
  rw [← neg_neg (ev c a), ← h3, neg_neg]

def ctx (l : List R) (i : Nat) : R := l.getD i 0

open Lean Meta Elab Tactic

partial def reify (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  let bin (c : Name) (a b : Expr) : MetaM Expr := do
    return mkApp2 (mkConst c) (← reify atoms a) (← reify atoms b)
  let atom : MetaM Expr := do
    let as ← atoms.get
    for i in [0:as.size] do
      if ← isDefEq as[i]! e then return mkApp (mkConst ``E.var) (mkNatLit i)
    atoms.set (as.push e)
    return mkApp (mkConst ``E.var) (mkNatLit as.size)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``E.mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin ``E.sub a b
  | (``Neg.neg, #[_, _, a]) => return mkApp (mkConst ``E.neg) (← reify atoms a)
  | (``CRing.pw, #[_, _, a, n]) =>
    match (← whnf n).rawNatLit? <|> n.nat? with
    | some k => return mkApp2 (mkConst ``E.pw) (← reify atoms a) (mkRawNatLit k)
    | none => atom
  | (``CRing.nc, #[_, _, n]) =>
    match n.nat? with
    | some k => return mkApp (mkConst ``E.nat) (mkRawNatLit k)
    | none => atom
  | (``CRing.ic, #[_, _, n]) =>
    if n.int?.isSome then return mkApp (mkConst ``E.int) n else atom
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some 0 => return mkConst ``E.zero
    | some 1 => return mkConst ``E.one
    | _ => atom
  | (``Zero.zero, _) => return mkConst ``E.zero
  | (``One.one, _) => return mkConst ``E.one
  | _ => atom

/-- Proves equalities that hold in every commutative ring. -/
elab "cring" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← Core.betaReduce (← whnfR t)
  let some (R, a, b) := t.eq? | throwError "cring: not an equality"
  let inst ← synthInstance (← mkAppM ``CRing #[R])
  let atoms ← IO.mkRef #[]
  let ea ← reify atoms a
  let eb ← reify atoms b
  let l ← mkListLit R (← atoms.get).toList
  let c ← mkAppOptM ``ctx #[R, inst, l]
  let nrm := mkApp (mkConst ``norm) (mkApp2 (mkConst ``E.sub) ea eb)
  let isE ← mkAppM ``List.isEmpty #[nrm]
  let r ← withDefault <| whnfD isE
  unless r.isConstOf ``Bool.true do throwError "cring: normal forms differ in{indentExpr t}"
  let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq isE (mkConst ``Bool.true))
  let pf ← mkAppOptM ``sound #[R, inst, c, ea, eb, h]
  let pfT ← mkExpectedTypeHint pf t
  g.assign pfT

end Refl

/-- Deduce an equation from another one, multiplied by `k`. -/
theorem lc {R : Type} [CRing R] {a b c d : R} (h : c = d) (k : R) (e : a + k * d = b + k * c) : a = b := by
  subst h
  have : a + k * c + -(k*c) = b + k * c + -(k*c) := by rw [e]
  rwa [add_assoc, add_assoc, add_neg, add_zero, add_zero] at this

section test
variable {R : Type} [CRing R] (a b c : R)
example : (a + b) * (a - b) = a * a - b * b := by cring
example : pw (a + b + c) 3 - pw a 3 = (b + c) * (a * a * ic 3 + ic 3 * a * (b + c) + pw (b+c) 2) := by cring
end test
end RelRoots
