import RelRoots.Rationals
import RelRoots.Sequences
/-!
# The real numbers

Real numbers are Cauchy sequences of rational numbers up to sequences tending to zero.
The file proves that they form a complete Archimedean ordered field.
-/
namespace RelRoots
open CRing OField AbsField

/-- Cauchy sequences of rational numbers. -/
def CauQ : Type := { s : Nat → Q // Cau s }
namespace CauQ
def rel (s t : CauQ) : Prop := Lim (fun n => s.1 n - t.1 n) 0
theorem sub_zero' (a : Q) : a - 0 = a := by cring
theorem rel_of_eq {s t : CauQ} (h : ∀ n, s.1 n = t.1 n) : rel s t := by
  intro e he
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  rw [h n, show t.1 n - t.1 n - 0 = 0 by cring, abs_zero]; exact he
instance setoid : Setoid CauQ := ⟨rel, fun s => rel_of_eq fun _ => rfl, fun {s t} h => by
    have := h.smul (-1)
    rw [show (-1 * 0 : Q) = 0 by cring] at this
    have e : (fun n => t.1 n - s.1 n) = fun n => -1 * (s.1 n - t.1 n) := by funext n; cring
    show Lim (fun n => t.1 n - s.1 n) 0
    rw [e]; exact this,
  fun {s t r} h h' => by
    have := h.add h'
    rw [show (0 + 0 : Q) = 0 by cring] at this
    have e : (fun n => s.1 n - r.1 n) = fun n => s.1 n - t.1 n + (t.1 n - r.1 n) := by funext n; cring
    show Lim (fun n => s.1 n - r.1 n) 0
    rw [e]; exact this⟩
/-- `s ≤ t` for the limits of the sequences. -/
def le (s t : CauQ) : Prop := ∀ e : Q, 0 < e → ∃ N, ∀ n, N ≤ n → s.1 n ≤ t.1 n + e
theorem le_of_rel {s t : CauQ} (h : rel s t) : le s t := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_lt_left (hN n hn)
  exact le_of (le_of_lt (sub_pos h1)) (by cring)
theorem le_trans' {s t r : CauQ} (h : le s t) (h' : le t r) : le s r := by
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨M, hM⟩ := h' d hd
  refine ⟨N + M, fun n hn => ?_⟩
  exact le_of (add_nonneg (sub_nonneg (hN n (by omega))) (sub_nonneg (hM n (by omega)))) (by rw [← hde]; cring)
theorem rel_of_le {s t : CauQ} (h : le s t) (h' : le t s) : rel s t := by
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨M, hM⟩ := h' d hd
  refine ⟨N + M, fun n hn => ?_⟩
  dsimp only
  apply abs_lt
  · exact lt_of (add_pos hd (sub_nonneg (hN n (by omega)))) (by rw [← hde]; cring)
  · exact lt_of (add_pos hd (sub_nonneg (hM n (by omega)))) (by rw [← hde]; cring)
def add (s t : CauQ) : CauQ := ⟨fun n => s.1 n + t.1 n, s.2.add t.2⟩
def mul (s t : CauQ) : CauQ := ⟨fun n => s.1 n * t.1 n, s.2.mul t.2⟩
def neg (s : CauQ) : CauQ := ⟨fun n => -s.1 n, s.2.neg⟩
def const (a : Q) : CauQ := ⟨fun _ => a, Cau.const a⟩
theorem le_total' (s t : CauQ) : le s t ∨ le t s := by
  apply Classical.byContradiction
  intro hc
  have h1 : ¬ le s t := fun h => hc (.inl h)
  apply hc; right
  obtain ⟨e, he, h2⟩ : ∃ e : Q, 0 < e ∧ ∀ N, ∃ n, N ≤ n ∧ ¬ s.1 n ≤ t.1 n + e := by
    apply Classical.byContradiction
    intro hc2
    apply h1
    intro e he
    apply Classical.byContradiction
    intro hc3
    apply hc2
    refine ⟨e, he, fun N => ?_⟩
    apply Classical.byContradiction
    intro hc4
    exact hc3 ⟨N, fun n hn => Classical.byContradiction fun h => hc4 ⟨n, hn, h⟩⟩
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := s.2 d hd
  obtain ⟨M, hM⟩ := t.2 d hd
  obtain ⟨n, hn, h3⟩ := h2 (N + M)
  intro e' he'
  refine ⟨N + M, fun m hm => ?_⟩
  have h4 := abs_lt_right (hN m n (by omega) (by omega))
  have h5 := abs_lt_left (hM m n (by omega) (by omega))
  have h3 := le_of_lt (sub_pos h3)
  exact le_of (add_nonneg (add_nonneg h3 (le_of_lt he')) (add_nonneg (le_of_lt (sub_pos h4)) (le_of_lt (sub_pos h5))))
    (by rw [← hde]; cring)
end CauQ

/-- The real numbers. -/
def Real : Type := Quotient CauQ.setoid

namespace Real
def mk (s : CauQ) : Real := Quotient.mk CauQ.setoid s
def add : Real → Real → Real := Quotient.lift₂ (fun s t => mk (CauQ.add s t)) (by
  intro s t s' t' h h'
  apply Quotient.sound
  have := Lim.add h h'
  rw [show (0 + 0 : Q) = 0 by cring] at this
  have e : (fun n => s.1 n + t.1 n - (s'.1 n + t'.1 n)) = fun n => s.1 n - s'.1 n + (t.1 n - t'.1 n) := by
    funext n; cring
  show Lim (fun n => s.1 n + t.1 n - (s'.1 n + t'.1 n)) 0
  rw [e]; exact this)
def mul : Real → Real → Real := Quotient.lift₂ (fun s t => mk (CauQ.mul s t)) (by
  intro s t s' t' h h'
  apply Quotient.sound
  obtain ⟨B, _, hB⟩ := t.2.bdd
  obtain ⟨C, _, hC⟩ := s'.2.bdd
  have := (Lim.mul_bdd h hB).add (Lim.mul_bdd h' hC)
  rw [show (0 + 0 : Q) = 0 by cring] at this
  have e : (fun n => s.1 n * t.1 n - s'.1 n * t'.1 n)
      = fun n => (s.1 n - s'.1 n) * t.1 n + (t.1 n - t'.1 n) * s'.1 n := by
    funext n; cring
  show Lim (fun n => s.1 n * t.1 n - s'.1 n * t'.1 n) 0
  rw [e]; exact this)
def neg : Real → Real := Quotient.lift (fun s => mk (CauQ.neg s)) (by
  intro s t h
  apply Quotient.sound
  have := Lim.smul (-1) h
  rw [show (-1 * 0 : Q) = 0 by cring] at this
  have e : (fun n => -s.1 n - -t.1 n) = fun n => -1 * (s.1 n - t.1 n) := by funext n; cring
  show Lim (fun n => -s.1 n - -t.1 n) 0
  rw [e]; exact this)
def le : Real → Real → Prop := Quotient.lift₂ CauQ.le (by
  intro s t s' t' h h'
  apply propext
  constructor
  · intro h1
    exact CauQ.le_trans' (CauQ.le_trans' (CauQ.le_of_rel (CauQ.setoid.symm h)) h1) (CauQ.le_of_rel h')
  · intro h1
    exact CauQ.le_trans' (CauQ.le_trans' (CauQ.le_of_rel h) h1) (CauQ.le_of_rel (CauQ.setoid.symm h')))
/-- A rational number as a real number. -/
def ofQ (a : Q) : Real := mk (CauQ.const a)

instance : CRing Real where
  zero := ofQ 0
  one := ofQ 1
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  add_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => add_assoc _ _ _)
  add_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => add_comm _ _)
  add_zero a := by
    induction a using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => add_zero _)
  add_neg a := by
    induction a using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => add_neg _)
  sub_eq _ _ := rfl
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => mul_assoc _ _ _)
  mul_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => mul_comm _ _)
  mul_one a := by
    induction a using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => mul_one _)
  mul_add a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact Quotient.sound (CauQ.rel_of_eq fun n => mul_add _ _ _)

theorem ofQ_nc : ∀ n : Nat, ofQ (nc n) = nc n
  | 0 => rfl
  | n + 1 => by
    show ofQ (nc n + 1) = nc n + 1
    rw [← ofQ_nc n]; rfl
theorem ofQ_le {a b : Q} : le (ofQ a) (ofQ b) ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    have hc : b < a := hc
    obtain ⟨d, hd, hde⟩ := exists_half (sub_pos hc)
    obtain ⟨N, hN⟩ := h d hd
    have h1 : a ≤ b + d := hN N (Nat.le_refl _)
    apply hd
    exact le_of (sub_nonneg h1) (lc hde (-1) (by cring))
  · intro h e he
    exact ⟨0, fun _ _ => le_trans _ _ _ h (le_of (le_of_lt he) (by cring))⟩

open Classical in
noncomputable instance : OField Real where
  inv a := if h : ∃ b, a * b = 1 then h.choose else 0
  mul_inv a ha := by
    have : ∃ b, a * b = 1 := by
      induction a using Quotient.ind
      rename_i s
      have h0 : ¬ Lim s.1 0 := by
        intro h
        apply ha
        apply Quotient.sound
        show Lim (fun n => s.1 n - 0) 0
        rw [show (fun n => s.1 n - 0) = s.1 from funext fun n => by cring]
        exact h
      obtain ⟨h1, h2⟩ := s.2.inv h0
      refine ⟨mk ⟨_, h1⟩, Quotient.sound ?_⟩
      intro e he
      obtain ⟨N, hN⟩ := h2 e he
      refine ⟨N, fun n hn => ?_⟩
      show abs (s.1 n * Fld.inv (s.1 n) - 1 - 0) < e
      rw [CauQ.sub_zero']; exact hN n hn
    show a * (if h : ∃ b, a * b = 1 then h.choose else 0) = 1
    rw [dif_pos this]; exact this.choose_spec
  nc_ne n h := by
    rw [← ofQ_nc] at h
    have h : ofQ (nc (n + 1)) = ofQ 0 := h
    have h1 : le (ofQ (nc (n + 1))) (ofQ 0) := by rw [h]; exact ofQ_le.mpr (le_refl _)
    exact nc_pos (K := Q) (Nat.succ_pos n) (ofQ_le.mp h1)
  le := le
  le_total a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact CauQ.le_total' _ _
  le_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact CauQ.le_trans'
  le_antisymm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    intro h h'; exact Quotient.sound (CauQ.rel_of_le h h')
  add_le a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i s t r
    intro (h : CauQ.le s t) e he
    obtain ⟨N, hN⟩ := h e he
    refine ⟨N, fun n hn => ?_⟩
    show s.1 n + r.1 n ≤ t.1 n + r.1 n + e
    exact le_of (sub_nonneg (hN n hn)) (by cring)
  mul_nonneg a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i s t
    intro (h : CauQ.le (CauQ.const 0) s) (h' : CauQ.le (CauQ.const 0) t) e he
    obtain ⟨B, hB0, hB⟩ := s.2.bdd
    obtain ⟨C, hC0, hC⟩ := t.2.bdd
    obtain ⟨c, hc, hc1, hce⟩ := exists_small (B + C + 1) he
    obtain ⟨N, hN⟩ := h c hc
    obtain ⟨M, hM⟩ := h' c hc
    refine ⟨N + M, fun n hn => ?_⟩
    have h1 : 0 ≤ s.1 n + c := hN n (by omega)
    have h2 : 0 ≤ t.1 n + c := hM n (by omega)
    have h3 : s.1 n ≤ B := le_trans _ _ _ (le_aabs _) (hB n)
    have h4 : t.1 n ≤ C := le_trans _ _ _ (le_aabs _) (hC n)
    have h5 := le_of_lt hc
    show 0 ≤ s.1 n * t.1 n + e
    refine le_of (add_nonneg (add_nonneg (mul_nonneg _ _ h1 h2) (le_of_lt (sub_pos hce)))
      (add_nonneg (mul_nonneg _ _ h5 (sub_nonneg h3)) (add_nonneg (mul_nonneg _ _ h5 (sub_nonneg h4))
        (mul_nonneg _ _ h5 (sub_nonneg hc1))))) ?_
    cring
  arch a := by
    induction a using Quotient.ind
    rename_i s
    obtain ⟨B, _, hB⟩ := s.2.bdd
    obtain ⟨n, hn⟩ := arch B
    refine ⟨n, ?_⟩
    rw [← ofQ_nc]
    intro e he
    refine ⟨0, fun m _ => ?_⟩
    show s.1 m ≤ nc n + e
    exact le_trans _ _ _ (le_trans _ _ _ (le_aabs _) (hB m)) (le_trans _ _ _ hn (le_of (le_of_lt he) (by cring)))

theorem ofQ_le' {a b : Q} : ofQ a ≤ ofQ b ↔ a ≤ b := ofQ_le
theorem ofQ_lt {a b : Q} : ofQ a < ofQ b ↔ a < b := not_congr ofQ_le
theorem ofQ_sub (a b : Q) : ofQ (a - b) = ofQ a - ofQ b := rfl
theorem ofQ_neg (a : Q) : ofQ (-a) = -ofQ a := rfl
theorem ofQ_mul (a b : Q) : ofQ (a * b) = ofQ a * ofQ b := rfl

theorem ofQ_abs (a : Q) : abs (ofQ a) = ofQ (abs a) := by
  rcases le_total 0 a with h | h
  · rw [abs_self, abs_self, aabs_of_nonneg h, aabs_of_nonneg]; exact ofQ_le'.mpr h
  · rw [abs_self, abs_self, aabs_of_nonpos h, aabs_of_nonpos]
    · rfl
    · exact ofQ_le'.mpr h

/-- A positive rational number below a positive real number. -/
theorem exists_rat {e : Real} (he : 0 < e) : ∃ q : Q, 0 < q ∧ ofQ q < e := by
  obtain ⟨n, hn⟩ := arch' (a := 1) he
  have hp : (0 : Q) < nc (n + 1) := nc_pos (Nat.succ_pos n)
  refine ⟨Fld.inv (nc (n + 1)), inv_pos hp, ?_⟩
  have h1 : ofQ (Fld.inv (nc (n+1))) * nc (n+1) = 1 := by
    rw [← ofQ_nc, ← ofQ_mul, mul_comm, Fld.mul_inv _ (ne_of_gt hp)]; rfl
  have h2 : (0 : Real) < ofQ (Fld.inv (nc (n+1))) := ofQ_lt.mpr (inv_pos hp)
  have h3 : (1 : Real) < nc (n + 1) * e := lt_of_lt_of_le hn (le_of (le_of_lt he) (by
    show (nc n + 1) * e - _ = _; cring))
  have h4 := mul_lt_mul_left h2 h3
  refine lt_of_le_of_lt (le_of_eq (mul_one _).symm) (lt_of_lt_of_le h4 (le_of_eq ?_))
  exact lc h1 e (by cring)

/-- A Cauchy sequence of rational numbers converges to the real number it defines. -/
theorem lim_ofQ (s : CauQ) : Lim (fun j => ofQ (s.1 j)) (mk s) := by
  intro e he
  obtain ⟨q, hq, hqe⟩ := exists_rat he
  obtain ⟨N, hN⟩ := s.2 q hq
  refine ⟨N, fun j hj => lt_of_le_of_lt ?_ hqe⟩
  apply aabs_le
  · intro d hd
    refine ⟨N, fun n hn => ?_⟩
    have h1 := abs_lt_left (hN j n hj hn)
    show s.1 j + -s.1 n ≤ q + d
    exact le_of (add_nonneg (le_of_lt (sub_pos h1)) (le_of_lt hd)) (by cring)
  · intro d hd
    refine ⟨N, fun n hn => ?_⟩
    have h1 := abs_lt_right (hN j n hj hn)
    show -(s.1 j + -s.1 n) ≤ q + d
    exact le_of (add_nonneg (le_of_lt (sub_pos h1)) (le_of_lt hd)) (by cring)

theorem approx (x : Real) {e : Real} (he : 0 < e) : ∃ q : Q, abs (x - ofQ q) < e := by
  induction x using Quotient.ind
  rename_i s
  obtain ⟨N, hN⟩ := lim_ofQ s e he
  exact ⟨s.1 N, by rw [abs_sub_comm]; exact hN N (Nat.le_refl _)⟩

/-- The real numbers are complete. -/
theorem complete : Complete Real := by
  intro s hs
  have hp : ∀ j : Nat, (0 : Real) < Fld.inv (nc (j + 1)) := fun j => inv_pos (nc_pos (Nat.succ_pos j))
  let q : Nat → Q := fun j => (approx (s j) (hp j)).choose
  have hq : ∀ j, abs (s j - ofQ (q j)) < Fld.inv (nc (j + 1)) := fun j => (approx (s j) (hp j)).choose_spec
  have small : ∀ e : Real, 0 < e → ∃ N, ∀ j, N ≤ j → abs (s j - ofQ (q j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := arch' (a := 1) he
    refine ⟨N, fun j hj => lt_trans (hq j) ?_⟩
    have h1 : (0 : Real) < nc (j + 1) := nc_pos (Nat.succ_pos j)
    have h2 : (nc N : Real) ≤ nc (j + 1) := nc_le (by omega)
    have h3 : 1 < nc (j + 1) * e := lt_of_lt_of_le hN (by
      rw [mul_comm, mul_comm _ e]; exact mul_le_mul_left (le_of_lt he) h2)
    have h4 := mul_lt_mul_left (hp j) h3
    have h5 := Fld.mul_inv _ (ne_of_gt h1)
    refine lt_of_le_of_lt (le_of_eq (mul_one _).symm) (lt_of_lt_of_le h4 (le_of_eq ?_))
    exact lc h5 e (by cring)
  have hc : Cau q := by
    intro e he
    have he' : (0 : Real) < ofQ e := ofQ_lt.mpr he
    obtain ⟨d, hd, hde⟩ := exists_half he'
    obtain ⟨d', hd', hde'⟩ := exists_half hd
    obtain ⟨N, hN⟩ := small d' hd'
    obtain ⟨M, hM⟩ := hs d hd
    refine ⟨N + M, fun m n hm hn => ofQ_lt.mp ?_⟩
    rw [← ofQ_abs, ofQ_sub]
    have h1 := abs_add (s m - s n) ((s n - ofQ (q n)) - (s m - ofQ (q m)))
    rw [show s m - s n + ((s n - ofQ (q n)) - (s m - ofQ (q m))) = ofQ (q m) - ofQ (q n) by cring] at h1
    have h2 := abs_sub (s n - ofQ (q n)) (s m - ofQ (q m))
    have h3 := add_lt_add (hN n (by omega)) (le_of_lt (hN m (by omega)))
    have h4 := add_lt_add (hM m n (by omega) (by omega)) (le_trans _ _ _ h2 (le_of_lt h3))
    refine lt_of_le_of_lt h1 (lt_of_lt_of_le h4 (le_of_eq ?_))
    rw [hde', hde]
  refine ⟨mk ⟨q, hc⟩, ?_⟩
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := small d hd
  obtain ⟨M, hM⟩ := lim_ofQ ⟨q, hc⟩ d hd
  refine ⟨N + M, fun n hn => ?_⟩
  have h1 := abs_add (s n - ofQ (q n)) (ofQ (q n) - mk ⟨q, hc⟩)
  rw [show s n - ofQ (q n) + (ofQ (q n) - mk ⟨q, hc⟩) = s n - mk ⟨q, hc⟩ by cring] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [← hde]
  exact add_lt_add (hN n (by omega)) (le_of_lt (hM n (by omega)))
end Real
end RelRoots
