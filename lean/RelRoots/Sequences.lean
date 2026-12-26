import RelRoots.Order
/-!
# Cauchy sequences in a field with absolute value
-/
namespace RelRoots
open CRing OField AbsField

/-! ### The absolute value of an ordered field -/
section
variable {K : Type} [OField K]

open Classical in
noncomputable def aabs (a : K) : K := if 0 ≤ a then a else -a

theorem aabs_of_nonneg {a : K} (h : 0 ≤ a) : aabs a = a := if_pos h
theorem neg_nonneg {a : K} (h : a ≤ 0) : 0 ≤ -a :=
  le_trans _ _ _ (sub_nonneg h) (le_of_eq (by cring))
theorem aabs_of_nonpos {a : K} (h : a ≤ 0) : aabs a = -a := by
  by_cases h' : 0 ≤ a
  · have := le_antisymm _ _ h h'; subst this; rw [aabs_of_nonneg h]; cring
  · exact if_neg h'
theorem aabs_nonneg (a : K) : 0 ≤ aabs a := by
  rcases le_total 0 a with h | h
  · rw [aabs_of_nonneg h]; exact h
  · rw [aabs_of_nonpos h]; exact neg_nonneg h
theorem le_aabs (a : K) : a ≤ aabs a := by
  rcases le_total 0 a with h | h
  · rw [aabs_of_nonneg h]; exact le_refl _
  · exact le_trans _ _ _ h (aabs_nonneg a)
theorem aabs_neg (a : K) : aabs (-a) = aabs a := by
  rcases le_total 0 a with h | h
  · rw [aabs_of_nonneg h, aabs_of_nonpos, neg_neg]
    exact le_of h (by cring)
  · rw [aabs_of_nonpos h, aabs_of_nonneg (neg_nonneg h)]
theorem neg_le_aabs (a : K) : -a ≤ aabs a := aabs_neg a ▸ le_aabs (-a)
theorem aabs_le {a b : K} (h : a ≤ b) (h' : -a ≤ b) : aabs a ≤ b := by
  rcases le_total 0 a with h0 | h0
  · rwa [aabs_of_nonneg h0]
  · rwa [aabs_of_nonpos h0]
theorem aabs_cases (a : K) : aabs a = a ∨ aabs a = -a :=
  (le_total 0 a).imp aabs_of_nonneg aabs_of_nonpos

noncomputable instance selfAbs : AbsField K K where
  abs := aabs
  abs_nonneg := aabs_nonneg
  abs_eq_zero a h := by
    apply le_antisymm
    · exact h ▸ le_aabs a
    · have h2 := neg_le_aabs a
      rw [h] at h2
      exact le_of (sub_nonneg h2) (by cring)
  abs_mul a b := by
    have key : ∀ a b : K, 0 ≤ a → aabs (a * b) = aabs a * aabs b := by
      intro a b ha
      rw [aabs_of_nonneg ha]
      rcases le_total 0 b with h | h
      · rw [aabs_of_nonneg h, aabs_of_nonneg (mul_nonneg _ _ ha h)]
      · rw [aabs_of_nonpos h, aabs_of_nonpos (le_of (mul_nonneg _ _ ha (neg_nonneg h)) (by cring))]; cring
    rcases le_total 0 a with h | h
    · exact key a b h
    · rw [← aabs_neg a, ← key _ b (neg_nonneg h), ← aabs_neg (a * b)]; congr 1; cring
  abs_add a b := by
    apply aabs_le
    · exact add_le_add (le_aabs a) (le_aabs b)
    · rw [neg_add]; exact add_le_add (neg_le_aabs a) (neg_le_aabs b)
  abs_nc n := aabs_of_nonneg (nc_nonneg n)

theorem abs_self (a : K) : abs a = aabs a := rfl
theorem abs_lt_left {a e : K} (h : abs a < e) : a < e := lt_of_le_of_lt (le_aabs a) h
theorem abs_lt_right {a e : K} (h : abs a < e) : -a < e := lt_of_le_of_lt (neg_le_aabs a) h
theorem abs_lt {a e : K} (h : a < e) (h' : -a < e) : abs a < e := by
  rcases aabs_cases a with h2 | h2
  · rw [abs_self, h2]; exact h
  · rw [abs_self, h2]; exact h'
end

/-! ### Sequences -/
section
variable {K F : Type} [OField K] [Fld F] [AbsField K F]

def Cau (s : Nat → F) : Prop :=
  ∀ e : K, 0 < e → ∃ N, ∀ m n, N ≤ m → N ≤ n → abs (s m - s n) < e
def Lim (s : Nat → F) (l : F) : Prop := ∀ e : K, 0 < e → ∃ N, ∀ n, N ≤ n → abs (s n - l) < e

/-- Every Cauchy sequence converges. -/
def Complete (F : Type) {K : Type} [OField K] [Fld F] [AbsField K F] : Prop :=
  ∀ s : Nat → F, Cau s → ∃ l, Lim s l

theorem Lim.add {s t : Nat → F} {a b : F} (h : Lim s a) (h' : Lim t b) : Lim (fun n => s n + t n) (a + b) := by
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨M, hM⟩ := h' d hd
  refine ⟨N + M, fun n hn => ?_⟩
  have h1 := abs_add (s n - a) (t n - b)
  rw [show s n - a + (t n - b) = s n + t n - (a + b) by cring] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [← hde]; exact add_lt_add (hN n (by omega)) (le_of_lt (hM n (by omega)))
theorem Lim.smul (k : F) {s : Nat → F} {a : F} (h : Lim s a) : Lim (fun n => k * s n) (k * a) := by
  intro e he
  obtain ⟨c, hc, _, hce⟩ := exists_small (abs k) he
  obtain ⟨N, hN⟩ := h c hc
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [show k * s n - k * a = k * (s n - a) by cring, abs_mul]
  refine lt_of_le_of_lt (mul_le_mul_left (abs_nonneg k) (le_of_lt (hN n hn))) ?_
  rw [mul_comm]; exact hce
theorem Lim.unique {s : Nat → F} {a b : F} (h : Lim s a) (h' : Lim s b) : a = b := by
  apply Classical.byContradiction
  intro hab
  obtain ⟨d, hd, hde⟩ := exists_half (abs_pos (Fld.sub_ne hab))
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨M, hM⟩ := h' d hd
  have h1 := abs_sub (s (N+M) - b) (s (N+M) - a)
  rw [show s (N+M) - b - (s (N+M) - a) = a - b by cring] at h1
  have h2 := add_lt_add (hM (N+M) (by omega)) (le_of_lt (hN (N+M) (by omega)))
  rw [hde] at h2
  exact h2 h1

theorem bdd_below {s : Nat → F} : ∀ N : Nat, ∃ B : K, 0 ≤ B ∧ ∀ n, n < N → abs (s n) ≤ B
  | 0 => ⟨0, le_refl _, fun n h => absurd h (by omega)⟩
  | N + 1 => by
    obtain ⟨B, h0, hB⟩ := bdd_below (s := s) N
    refine ⟨B + abs (s N), add_nonneg h0 (abs_nonneg _), fun n hn => ?_⟩
    by_cases h : n = N
    · subst h; exact le_of h0 (by cring)
    · exact le_trans _ _ _ (hB n (by omega)) (le_of (abs_nonneg (s N)) (by cring))
theorem Cau.bdd {s : Nat → F} (h : Cau s) : ∃ B : K, 0 ≤ B ∧ ∀ n, abs (s n) ≤ B := by
  obtain ⟨N, hN⟩ := h 1 zero_lt_one
  obtain ⟨B, h0, hB⟩ := bdd_below (s := s) (N + 1)
  refine ⟨B + 1, add_nonneg h0 zero_le_one, fun n => ?_⟩
  by_cases h : n < N + 1
  · exact le_trans _ _ _ (hB n h) (le_of zero_le_one (by cring))
  · have h1 := abs_add (s n - s N) (s N)
    rw [show s n - s N + s N = s n by cring] at h1
    refine le_trans _ _ _ h1 ?_
    rw [add_comm]
    exact add_le_add (hB N (by omega)) (le_of_lt (hN n N (by omega) (by omega)))

theorem Cau.const (a : F) : Cau fun _ => a := fun e he => ⟨0, fun _ _ _ _ => by
  dsimp only; rw [show a - a = 0 by cring, abs_zero]; exact he⟩
theorem Cau.add {s t : Nat → F} (h : Cau s) (h' : Cau t) : Cau fun n => s n + t n := by
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨M, hM⟩ := h' d hd
  refine ⟨N + M, fun m n hm hn => ?_⟩
  have h1 := abs_add (s m - s n) (t m - t n)
  rw [show s m - s n + (t m - t n) = s m + t m - (s n + t n) by cring] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [← hde]; exact add_lt_add (hN m n (by omega) (by omega)) (le_of_lt (hM m n (by omega) (by omega)))
theorem Cau.neg {s : Nat → F} (h : Cau s) : Cau fun n => -s n := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun m n hm hn => ?_⟩
  dsimp only
  rw [show -s m - -s n = -(s m - s n) by cring, abs_neg]; exact hN m n hm hn
theorem Cau.mul {s t : Nat → F} (h : Cau s) (h' : Cau t) : Cau fun n => s n * t n := by
  intro e he
  obtain ⟨B, hB0, hB⟩ := h.bdd
  obtain ⟨C, hC0, hC⟩ := h'.bdd
  obtain ⟨c, hc, _, hce⟩ := exists_small (B + C) he
  obtain ⟨N, hN⟩ := h c hc
  obtain ⟨M, hM⟩ := h' c hc
  refine ⟨N + M, fun m n hm hn => ?_⟩
  dsimp only
  rw [show s m * t m - s n * t n = s m * (t m - t n) + (s m - s n) * t n by cring]
  refine lt_of_le_of_lt (le_trans _ _ _ (abs_add _ _) ?_) hce
  rw [abs_mul, abs_mul, show c * (B + C) = B * c + c * C by cring]
  exact add_le_add (mul_le_mul (hB m) (le_of_lt (hM m n (by omega) (by omega))) (abs_nonneg _) hB0)
    (mul_le_mul (le_of_lt (hN m n (by omega) (by omega))) (hC n) (abs_nonneg _) (le_of_lt hc))

/-- A sequence tending to zero times a bounded sequence tends to zero. -/
theorem Lim.mul_bdd {s t : Nat → F} (h : Lim s 0) {B : K} (hB : ∀ n, abs (t n) ≤ B) :
    Lim (fun n => s n * t n) 0 := by
  intro e he
  obtain ⟨c, hc, _, hce⟩ := exists_small B he
  obtain ⟨N, hN⟩ := h c hc
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have z : ∀ y : F, y - 0 = y := fun y => by cring
  dsimp only
  rw [z] at h1 ⊢
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul (le_of_lt h1) (hB n) (abs_nonneg _) (le_of_lt hc)) hce

/-- A Cauchy sequence that does not tend to zero is bounded away from zero. -/
theorem Cau.away {s : Nat → F} (h : Cau s) (h0 : ¬ Lim s 0) : ∃ d : K, 0 < d ∧ ∃ N, ∀ n, N ≤ n → d ≤ abs (s n) := by
  have : ∃ e : K, 0 < e ∧ ∀ N, ∃ n, N ≤ n ∧ e ≤ abs (s n) := by
    apply Classical.byContradiction
    intro hc
    apply h0
    intro e he
    apply Classical.byContradiction
    intro hc2
    apply hc
    refine ⟨e, he, fun N => ?_⟩
    apply Classical.byContradiction
    intro hc3
    apply hc2
    refine ⟨N, fun n hn => ?_⟩
    rw [show s n - 0 = s n by cring]
    exact fun h' => hc3 ⟨n, hn, h'⟩
  obtain ⟨e, he, h1⟩ := this
  obtain ⟨d, hd, hde⟩ := exists_half he
  obtain ⟨N, hN⟩ := h d hd
  obtain ⟨n, hn, h2⟩ := h1 N
  refine ⟨d, hd, N, fun m hm => ?_⟩
  have h3 := abs_ge (s m) (s n)
  have h4 := le_of_lt (hN m n hm hn)
  refine le_trans _ _ _ ?_ h3
  exact le_of (add_nonneg (sub_nonneg h2) (sub_nonneg h4)) (by rw [← hde]; cring)

theorem Cau.inv {s : Nat → F} (h : Cau s) (h0 : ¬ Lim s 0) :
    Cau (fun n => Fld.inv (s n)) ∧ Lim (fun n => s n * Fld.inv (s n)) 1 := by
  obtain ⟨d, hd, N, hN⟩ := h.away h0
  have ne : ∀ n, N ≤ n → s n ≠ 0 := by
    intro n hn hz
    have := hN n hn
    rw [hz, abs_zero] at this; exact hd this
  have hi := Fld.mul_inv d (ne_of_gt hd)
  have hip := inv_pos hd
  have hinv : ∀ n, N ≤ n → abs (Fld.inv (s n)) ≤ Fld.inv d := by
    intro n hn
    have h1 := hN n hn
    have h2 : abs (s n) * abs (Fld.inv (s n)) = 1 := by rw [← abs_mul, Fld.mul_inv _ (ne n hn), abs_one]
    refine le_of (mul_nonneg _ _ (mul_nonneg _ _ (sub_nonneg h1) (abs_nonneg (Fld.inv (s n)))) (le_of_lt hip)) ?_
    exact lc h2 (-Fld.inv d) (lc hi (abs (Fld.inv (s n))) (by cring))
  constructor
  · intro e he
    obtain ⟨c, hc, _, hce⟩ := exists_small (Fld.inv d * Fld.inv d) he
    obtain ⟨M, hM⟩ := h c hc
    refine ⟨N + M, fun m n hm hn => ?_⟩
    have e1 := Fld.mul_inv _ (ne m (by omega))
    have e2 := Fld.mul_inv _ (ne n (by omega))
    have e3 : Fld.inv (s m) - Fld.inv (s n) = (s n - s m) * (Fld.inv (s m) * Fld.inv (s n)) :=
      lc e1 (Fld.inv (s n)) (lc e2 (-Fld.inv (s m)) (by cring))
    dsimp only
    rw [e3, abs_mul, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul (le_of_lt (hM n m (by omega) (by omega)))
      (mul_le_mul (hinv m (by omega)) (hinv n (by omega)) (abs_nonneg _) (le_of_lt hip))
      (mul_nonneg _ _ (abs_nonneg _) (abs_nonneg _)) (le_of_lt hc)) hce
  · intro e he
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [Fld.mul_inv _ (ne n hn), show (1 : F) - 1 = 0 by cring, abs_zero]; exact he
end
end RelRoots
