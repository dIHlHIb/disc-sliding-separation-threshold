import RelRoots.Field
/-!
# Archimedean ordered fields and absolute values
-/
namespace RelRoots
open CRing

/-- Archimedean totally ordered fields. -/
class OField (K : Type) extends Fld K, LE K where
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  add_le : ∀ a b c : K, a ≤ b → a + c ≤ b + c
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  arch : ∀ a : K, ∃ n : Nat, a ≤ nc n

/-- `a < b` means that `b ≤ a` fails. -/
instance (K : Type) [OField K] : LT K := ⟨fun a b => ¬ b ≤ a⟩

namespace OField
variable {K : Type} [OField K]
theorem le_refl (a : K) : a ≤ a := (le_total a a).elim id id
theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem not_le {a b : K} : ¬ a ≤ b ↔ b < a := Iff.rfl
theorem not_lt {a b : K} : ¬ a < b ↔ b ≤ a := Classical.not_not
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (le_total a b).elim id fun h' => absurd h' h
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (h' : b ≤ c) : a < c := fun h2 => h (le_trans _ _ _ h' h2)
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (h' : b < c) : a < c := fun h2 => h' (le_trans _ _ _ h2 h)
theorem lt_trans {a b c : K} (h : a < b) (h' : b < c) : a < c := lt_of_lt_of_le h (le_of_lt h')
theorem lt_irrefl (a : K) : ¬ a < a := fun h => h (le_refl a)
theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a := fun e => lt_irrefl a (e ▸ h)
theorem lt_of_le_of_ne {a b : K} (h : a ≤ b) (hn : a ≠ b) : a < b := fun h' => hn (le_antisymm _ _ h h')

/-- `a ≤ b` from `0 ≤ e` and `b - a = e`. -/
theorem le_of {a b e : K} (h : 0 ≤ e) (eq : b - a = e) : a ≤ b := by
  have := add_le _ _ a h
  rw [zero_add, ← eq] at this
  exact le_trans _ _ _ this (le_of_eq (by cring))
theorem sub_nonneg {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  have := add_le _ _ (-a) h
  rw [add_neg] at this
  exact le_trans _ _ _ this (le_of_eq (by cring))
theorem lt_of {a b e : K} (h : 0 < e) (eq : b - a = e) : a < b := fun h' => by
  have := sub_nonneg h'
  apply h
  exact le_of this (by rw [← eq]; cring)
theorem sub_pos {a b : K} (h : a < b) : 0 < b - a := fun h' => h (by
  have := sub_nonneg h'
  exact le_of this (by cring))
theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  le_trans _ _ _ hb (le_of ha (by cring))
theorem add_le_add {a b c d : K} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d :=
  le_of (add_nonneg (sub_nonneg h) (sub_nonneg h')) (by cring)
theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  lt_of_lt_of_le ha (le_of hb (by cring))
theorem add_lt_add {a b c d : K} (h : a < b) (h' : c ≤ d) : a + c < b + d :=
  lt_of (add_pos (sub_pos h) (sub_nonneg h')) (by cring)
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg _ _ (le_of_lt ha) (le_of_lt hb)) fun h =>
    Fld.mul_ne (ne_of_gt ha) (ne_of_gt hb) h.symm
theorem mul_le_mul_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  le_of (mul_nonneg _ _ hc (sub_nonneg h)) (by cring)
theorem mul_lt_mul_left {a b c : K} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  lt_of (mul_pos hc (sub_pos h)) (by cring)
theorem mul_le_mul {a b c d : K} (h : a ≤ b) (h' : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_of (add_nonneg (mul_nonneg _ _ (sub_nonneg h) hc) (mul_nonneg _ _ hb (sub_nonneg h'))) (by cring)
theorem mul_self_nonneg (a : K) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg _ _ h h
  · have := sub_nonneg h
    exact le_trans _ _ _ (mul_nonneg _ _ this this) (le_of_eq (by cring))
theorem zero_lt_one : (0 : K) < 1 :=
  lt_of_le_of_ne (le_trans _ _ _ (mul_self_nonneg 1) (le_of_eq (mul_one 1))) fun h => Fld.one_ne h.symm
theorem zero_le_one : (0 : K) ≤ 1 := le_of_lt zero_lt_one
theorem nc_nonneg : ∀ n : Nat, (0 : K) ≤ nc n
  | 0 => le_refl _
  | n + 1 => add_nonneg (nc_nonneg n) zero_le_one
theorem nc_pos {n : Nat} (h : 0 < n) : (0 : K) < nc n :=
  lt_of_le_of_ne (nc_nonneg n) fun e => Fld.nc_ne' h e.symm
theorem nc_le {m n : Nat} (h : m ≤ n) : (nc m : K) ≤ nc n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [nc_add]; exact le_of (nc_nonneg d) (by cring)
theorem one_le_nc {n : Nat} (h : 0 < n) : (1 : K) ≤ nc n :=
  le_trans _ _ _ (le_of_eq (zero_add 1).symm) (nc_le (m := 1) h)
theorem inv_pos {a : K} (h : 0 < a) : 0 < Fld.inv a := by
  rcases le_total (Fld.inv a) 0 with h' | h'
  · exfalso
    have h1 := mul_nonneg _ _ (le_of_lt h) (sub_nonneg h')
    have h2 := Fld.mul_inv a (ne_of_gt h)
    apply zero_lt_one (K := K)
    exact le_of h1 (lc h2 1 (by cring))
  · exact lt_of_le_of_ne h' fun e => Fld.inv_ne (ne_of_gt h) e.symm
theorem pw_nonneg {a : K} (h : 0 ≤ a) : ∀ n, 0 ≤ pw a n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg _ _ (pw_nonneg h n) h
theorem pw_pos {a : K} (h : 0 < a) : ∀ n, 0 < pw a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pw_pos h n) h
theorem pw_le {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n, pw a n ≤ pw b n
  | 0 => le_refl _
  | n + 1 => mul_le_mul (pw_le ha h n) h ha (pw_nonneg (le_trans _ _ _ ha h) n)
theorem one_le_pw {a : K} (h : 1 ≤ a) (n : Nat) : 1 ≤ pw a n := by
  have := pw_le zero_le_one h n; rwa [pw_one] at this
theorem pw_le_one {a : K} (h0 : 0 ≤ a) (h : a ≤ 1) (n : Nat) : pw a n ≤ 1 := by
  have := pw_le h0 h n; rwa [pw_one] at this
theorem pw_mono {a : K} (h : 1 ≤ a) {m n : Nat} (hm : m ≤ n) : pw a m ≤ pw a n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [pw_add]
  have := mul_le_mul_left (pw_nonneg (le_trans _ _ _ zero_le_one h) m) (one_le_pw h d)
  rwa [mul_one] at this
theorem pw_anti {a : K} (h0 : 0 ≤ a) (h : a ≤ 1) {m n : Nat} (hm : m ≤ n) : pw a n ≤ pw a m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [pw_add]
  have := mul_le_mul_left (pw_nonneg h0 m) (pw_le_one h0 h d)
  rwa [mul_one] at this

theorem pw_upper' {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ n, pw (1 + t) n ≤ 1 + (nc (2 ^ n) - 1) * t
  | 0 => le_of_eq (by show 1 = 1 + (0 + 1 - 1) * t; cring)
  | n + 1 => by
    have ih := pw_upper' h0 h1 n
    have h2 : 0 ≤ 1 + t := add_nonneg zero_le_one h0
    have h3 := mul_le_mul_left h2 ih
    refine le_trans _ _ _ (le_of_eq (mul_comm _ _)) (le_trans _ _ _ h3 ?_)
    rw [Nat.pow_succ, nc_mul]
    have hN : (1 : K) ≤ nc (2 ^ n) := one_le_nc (Nat.pow_pos (by omega))
    refine le_of (mul_nonneg _ _ (mul_nonneg _ _ (sub_nonneg hN) h0) (sub_nonneg h1)) ?_
    show 1 + (nc (2^n) * (0 + 1 + 1) - 1) * t - _ = _
    cring
/-- `(1+t)^n ≤ 1 + 2^n t` for `0 ≤ t ≤ 1`. -/
theorem pw_upper {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : Nat) : pw (1 + t) n ≤ 1 + nc (2 ^ n) * t :=
  le_trans _ _ _ (pw_upper' h0 h1 n) (le_of h0 (by cring))
/-- `1 - n t ≤ (1-t)^n` for `0 ≤ t ≤ 1`. -/
theorem pw_lower {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ n, 1 - nc n * t ≤ pw (1 - t) n
  | 0 => le_of_eq (by show 1 - 0 * t = 1; cring)
  | n + 1 => by
    have ih := pw_lower h0 h1 n
    have h3 := mul_le_mul_left (sub_nonneg h1) ih
    refine le_trans _ _ _ ?_ (le_trans _ _ _ h3 (le_of_eq (mul_comm _ _)))
    refine le_of (mul_nonneg _ _ (nc_nonneg n) (mul_nonneg _ _ h0 h0)) ?_
    show _ - (1 - (nc n + 1) * t) = _
    cring

theorem pw_decay {r : K} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∀ n, pw r n * (1 + nc n * (1 - r)) ≤ 1
  | 0 => le_of_eq (by show 1 * (1 + 0 * _) = 1; cring)
  | n + 1 => by
    refine le_trans _ _ _ ?_ (pw_decay h0 h1 n)
    have hy := sub_nonneg h1
    have h2 : 0 ≤ (1 - r) + nc n * (1 - r) := add_nonneg hy (mul_nonneg _ _ (nc_nonneg n) hy)
    refine le_of (mul_nonneg _ _ (pw_nonneg h0 n) (mul_nonneg _ _ hy h2)) ?_
    show _ - pw r n * r * (1 + (nc n + 1) * (1 - r)) = _
    cring

theorem arch' {a b : K} (hb : 0 < b) : ∃ n : Nat, a < nc n * b := by
  obtain ⟨n, hn⟩ := arch (a * Fld.inv b)
  refine ⟨n + 1, lt_of (add_pos hb (mul_nonneg _ _ (sub_nonneg hn) (le_of_lt hb))) ?_⟩
  have := Fld.mul_inv b (ne_of_gt hb)
  exact lc this a (by show (nc n + 1) * b - a + _ = _; cring)

/-- Powers of a number below one tend to zero. -/
theorem pw_small {r e : K} (h0 : 0 ≤ r) (h1 : r < 1) (he : 0 < e) : ∃ n0 : Nat, ∀ n, n0 ≤ n → pw r n < e := by
  obtain ⟨n0, hn⟩ := arch' (a := 1) (mul_pos (sub_pos h1) he)
  refine ⟨n0, fun n h => lt_of_le_of_lt (pw_anti h0 (le_of_lt h1) h) ?_⟩
  intro hc
  have h2 := pw_decay h0 (le_of_lt h1) n0
  have hy := le_of_lt (sub_pos h1)
  have h3 : 0 ≤ 1 + nc n0 * (1 - r) := add_nonneg zero_le_one (mul_nonneg _ _ (nc_nonneg _) hy)
  have h4 := mul_le_mul_left h3 hc
  apply hn
  refine le_trans _ _ _ ?_ (le_trans _ _ _ h4 (le_trans _ _ _ (le_of_eq (mul_comm _ _)) h2))
  exact le_of (le_of_lt he) (by cring)

theorem exists_min {a b : K} (ha : 0 < a) (hb : 0 < b) : ∃ c : K, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases le_total a b with h | h
  · exact ⟨a, ha, le_refl a, h⟩
  · exact ⟨b, hb, h, le_refl b⟩

/-- Half of a positive number. -/
theorem exists_half {a : K} (h : 0 < a) : ∃ b : K, 0 < b ∧ b + b = a := by
  have h2 := Fld.mul_inv (ic 2 : K) (Fld.nc_ne 1)
  refine ⟨a * Fld.inv (ic 2), mul_pos h (inv_pos (nc_pos (by omega : 0 < 2))), ?_⟩
  exact lc h2 a (by cring)

/-- A positive `c` with `c * T < e`. -/
theorem exists_small (T : K) {e : K} (he : 0 < e) : ∃ c : K, 0 < c ∧ c ≤ 1 ∧ c * T < e := by
  obtain ⟨n, hn⟩ := arch' (a := T) he
  obtain ⟨n, hn, hp⟩ : ∃ n, T < nc n * e ∧ 0 < n := by
    refine ⟨n + 1, lt_of_lt_of_le hn ?_, by omega⟩
    exact le_of (le_of_lt he) (by show (nc n + 1) * e - _ = _; cring)
  have hp' := nc_pos (K := K) hp
  have hi := Fld.mul_inv _ (ne_of_gt hp')
  refine ⟨Fld.inv (nc n), inv_pos hp', ?_, ?_⟩
  · refine le_of (mul_nonneg _ _ (sub_nonneg (one_le_nc hp)) (le_of_lt (inv_pos hp'))) ?_
    exact lc hi (-1) (by cring)
  · refine lt_of_lt_of_le (mul_lt_mul_left (inv_pos hp') hn) (le_of_eq ?_)
    exact lc hi e (by cring)
end OField

/-- A field `F` with an absolute value in the ordered field `K`, in which every
nonconstant polynomial has a root. The example is `ℂ` with values in `ℝ`. -/
class AbsField (K : outParam Type) (F : Type) [OField K] [Fld F] where
  abs : F → K
  abs_nonneg : ∀ a, 0 ≤ abs a
  abs_eq_zero : ∀ a, abs a = 0 → a = 0
  abs_mul : ∀ a b, abs (a * b) = abs a * abs b
  abs_add : ∀ a b, abs (a + b) ≤ abs a + abs b
  abs_nc : ∀ n : Nat, abs (nc n) = nc n

namespace AbsField
open OField
variable {K F : Type} [OField K] [Fld F] [AbsField K F]
theorem abs_one : abs (1 : F) = 1 := by
  have := abs_nc (F := F) 1
  rwa [show (nc 1 : F) = 1 from zero_add 1, show (nc 1 : K) = 1 from zero_add 1] at this
theorem abs_zero : abs (0 : F) = 0 := abs_nc 0
theorem abs_neg (a : F) : abs (-a) = abs a := by
  have h1 : abs (-1 : F) * abs (-1 : F) = 1 := by
    rw [← abs_mul, show (-1 * -1 : F) = 1 by cring, abs_one]
  have h0 := abs_nonneg (-1 : F)
  have h2 : (abs (-1 : F) - 1) * (abs (-1 : F) + 1) = 0 := lc h1 1 (by cring)
  have h3 : abs (-1 : F) = 1 := by
    rcases Fld.mul_eq_zero h2 with h | h
    · exact lc h 1 (by cring)
    · exact absurd h (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_of h0 (by cring))))
  rw [show -a = -1 * a by cring, abs_mul, h3, one_mul]
theorem abs_sub (a b : F) : abs (a - b) ≤ abs a + abs b := by
  have := abs_add a (-b); rwa [abs_neg, ← sub_eq] at this
theorem abs_sub_comm (a b : F) : abs (a - b) = abs (b - a) := by
  rw [← abs_neg]; congr 1; cring
theorem abs_pos {a : F} (h : a ≠ 0) : 0 < abs a :=
  lt_of_le_of_ne (abs_nonneg a) fun e => h (abs_eq_zero a e.symm)
theorem abs_pw (a : F) : ∀ n, abs (pw a n) = pw (abs a) n
  | 0 => abs_one
  | n + 1 => by show abs (pw a n * a) = _ * _; rw [abs_mul, abs_pw a n]
theorem abs_inv {a : F} (h : a ≠ 0) : abs (Fld.inv a) = Fld.inv (abs a) := by
  apply Fld.cancel (ne_of_gt (abs_pos h))
  rw [← abs_mul, Fld.mul_inv a h, Fld.mul_inv _ (ne_of_gt (abs_pos h)), abs_one]
/-- `|a| ≥ |b| - |a - b|`. -/
theorem abs_ge (a b : F) : abs b - abs (a - b) ≤ abs a := by
  have := abs_sub a (a - b)
  rw [show a - (a - b) = b by cring] at this
  exact le_of (sub_nonneg this) (by cring)
theorem abs_prodL {α : Type} (f : α → F) (l : List α) : abs (prodL f l) = prodL (fun a => abs (f a)) l := by
  induction l with
  | nil => exact abs_one
  | cons a l ih => show abs (_ * _) = _ * _; rw [abs_mul, ih]
end AbsField
end RelRoots
