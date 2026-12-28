import Std

/-! Author dIHlHIb. AI-made, no human review.
Section 6. Contract relay chains, forks and the OR trees at the ends
of incidence wires. A branch represents a conjunction followed by its
outgoing demand. Unused ports have dummy labels and no constraints. -/
namespace Discs.Bridge

abbrev Formula (v c : Nat) := Fin c → Fin v → Bool → Prop
variable {v c : Nat}
def Sat (f : Formula v c) := ∃ a : Fin v → Bool,
  ∀ i, ∃ x b, f i x b ∧ a x = b

inductive Event (v c : Nat)
  | sign (x : Fin v) (b : Bool)
  | clauseQ (i : Fin c) (x : Fin v) (b : Bool)
  | clauseOut (i : Fin c)
  | varQ (x : Fin v) (b : Bool)
  | varOut (x : Fin v)
  | bridge
  deriving DecidableEq
open Event

def present (f : Formula v c) (x) (b) := ∃ i, f i x b

/-- Clauses read forward, variables read backward. Each branch also
needs its row input. A missing sign on the variable side is open. -/
structure Legal (f : Formula v c) (r : Event v c → Nat) : Prop where
  serial : ∀ e g, r e = r g → e = g
  input : ∀ i x b, f i x b → r (.sign x b) < r (.clauseQ i x b)
  prev : ∀ i x b, f i x b → ∀ j : Fin c, j.val+1 = i.val →
    r (.clauseOut j) < r (.clauseQ i x b)
  merge : ∀ i, ∃ x b, f i x b ∧ r (.clauseQ i x b) < r (.clauseOut i)
  left : ∀ i : Fin c, i.val+1 = c → r (.clauseOut i) < r bridge
  backInput : ∀ x b, present f x b → r (.varQ x b) < r (.sign x b)
  backPrev : ∀ (x : Fin v) b (y : Fin v), y.val+1 = x.val → r (.varQ x b) < r (.varOut y)
  backMerge : ∀ x, ∃ b, r (.varOut x) < r (.varQ x b)
  right : ∀ x : Fin v, x.val+1 = v → r bridge < r (.varOut x)

def BridgeEquivalence : Prop :=
  ∀ v c (f : Formula v c), Sat f ↔ ∃ r, Legal f r

theorem descend {n : Nat} {p : Fin n → Prop}
    (last : ∀ i : Fin n, i.val+1 = n → p i)
    (step : ∀ i j : Fin n, i.val+1 = j.val → p j → p i) : ∀ i, p i := by
  intro i
  generalize h : n-i.val = k
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases eq : i.val+1 = n
    · exact last i eq
    · let j : Fin n := ⟨i.val+1,by omega⟩
      exact step i j rfl (ih j (by unfold j; simp; omega))

theorem extract {f : Formula v c} {r} (h : Legal f r) : Sat f := by
  classical
  have left : ∀ i, r (clauseOut i) < r bridge := by
    apply descend h.left
    intro i j e hj
    obtain ⟨x,b,m,t⟩ := h.merge j
    exact Nat.lt_trans (h.prev j x b m i e) (Nat.lt_trans t hj)
  have right : ∀ x, r bridge < r (varOut x) := by
    apply descend h.right
    intro x y e hy
    obtain ⟨b,t⟩ := h.backMerge y
    exact Nat.lt_trans hy (Nat.lt_trans t (h.backPrev y b x e))
  refine ⟨fun x => if present f x true then decide (r (sign x true) < r bridge) else false,
    fun i => ?_⟩
  obtain ⟨x,b,m,t⟩ := h.merge i
  have early := Nat.lt_trans (h.input i x b m) (Nat.lt_trans t (left i))
  by_cases yes : present f x true
  · obtain ⟨a,u⟩ := h.backMerge x
    refine ⟨x,b,m,?_⟩
    dsimp only; rw [if_pos yes]
    cases b with
    | true => exact decide_eq_true early
    | false =>
      have late := Nat.lt_trans (right x) u
      cases a with
      | false => have := h.backInput x false ⟨i,m⟩; omega
      | true => exact decide_eq_false (Nat.not_lt.mpr
          (Nat.le_of_lt (Nat.lt_trans late (h.backInput x true yes))))
  · cases b with
    | true => exact False.elim (yes ⟨i,m⟩)
    | false =>
      -- Without a positive port its dummy rank carries no information.
      exact ⟨x,false,m,if_neg yes⟩

def labels (v c : Nat) : List (Event v c) :=
  let vars := List.finRange v
  let cls := List.finRange c
  bridge :: (vars.flatMap fun x => [sign x true,sign x false,varQ x true,varQ x false,varOut x]) ++
    cls.flatMap (fun i => clauseOut i :: vars.flatMap (fun x => [clauseQ i x true,clauseQ i x false]))

theorem listed (e : Event v c) : e ∈ labels v c := by
  have all (n : Nat) (i : Fin n) : i ∈ List.finRange n := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,by simp,by simp⟩
  cases e with
  | sign x b => cases b <;> simp [labels,all]
  | clauseQ i x b => cases b <;> simp [labels,all]
  | varQ x b => cases b <;> simp [labels,all]
  | clauseOut i => simp [labels,all]
  | varOut x => simp [labels,all]
  | bridge => simp [labels,all]

theorem lookup {α : Type} [DecidableEq α] {l : List α} {x} (h : x ∈ l) :
    l[l.idxOf x]? = some x := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp
    · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

/-- Separate ties without disturbing strict precedence. -/
def rank (stage : Event v c → Nat) (e : Event v c) :=
  stage e * (labels v c).length + (labels v c).idxOf e

theorem earlier {s : Event v c → Nat} {x y} (h : s x < s y) : rank s x < rank s y := by
  have b := List.idxOf_lt_length (listed x)
  have t := Nat.mul_le_mul_right (labels v c).length h
  rw [Nat.succ_mul] at t
  unfold rank
  omega

theorem uniqueRank (s : Event v c → Nat) (x y) (e : rank s x = rank s y) : x = y := by
  rcases Nat.lt_trichotomy (s x) (s y) with lt|eq|gt
  · exact False.elim ((Nat.ne_of_lt (earlier lt)) e)
  · unfold rank at e
    rw [eq] at e
    have h := Nat.add_left_cancel e
    have a := lookup (listed x)
    rw [h] at a
    exact Option.some.inj (a.symm.trans (lookup (listed y)))
  · exact False.elim ((Nat.ne_of_lt (earlier gt)) e.symm)

def phase (a : Fin v → Bool) : Event v c → Nat
  | sign x b => if a x = b then 1 else 2*c+2*v+6
  | clauseQ i x b => if a x = b then 2*i.val+2 else 2*c+2*v+7
  | clauseOut i => 2*i.val+3
  | varQ x b => if a x = b then 0 else 2*c+2*v+5-2*x.val
  | varOut x => 2*c+2*v+4-2*x.val
  | bridge => 2*c+3

theorem realize {f : Formula v c} {a : Fin v → Bool}
    (sat : ∀ i, ∃ x b, f i x b ∧ a x = b) : Legal f (rank (phase a)) := by
  refine ⟨uniqueRank _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i x b _; apply earlier; simp only [phase]; split <;> omega
  · intro i x b _ j e; apply earlier; simp only [phase]; split <;> omega
  · intro i
    obtain ⟨x,b,m,e⟩ := sat i
    refine ⟨x,b,m,earlier ?_⟩
    simp only [phase,if_pos e]; omega
  · intro i _; apply earlier; simp only [phase]; omega
  · intro x b _; apply earlier; simp only [phase]; split <;> omega
  · intro x b y e; apply earlier; simp only [phase]; split <;> omega
  · intro x
    refine ⟨!(a x),earlier ?_⟩
    have h : a x ≠ !(a x) := by cases a x <;> decide
    simp only [phase,if_neg h]; omega
  · intro x _; apply earlier; simp only [phase]; omega

theorem bridge_iff : BridgeEquivalence := by
  intro v c f
  constructor
  · rintro ⟨a,h⟩; exact ⟨_,realize h⟩
  · rintro ⟨_,h⟩; exact extract h

#print axioms bridge_iff

end Discs.Bridge
