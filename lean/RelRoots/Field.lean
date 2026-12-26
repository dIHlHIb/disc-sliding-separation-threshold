import RelRoots.Powers
/-!
# Fields of characteristic zero
-/
namespace RelRoots
open CRing

/-- Fields of characteristic zero. -/
class Fld (F : Type) extends CRing F where
  inv : F → F
  mul_inv : ∀ a : F, a ≠ 0 → a * inv a = 1
  nc_ne : ∀ n : Nat, (nc (n + 1) : F) ≠ 0

namespace Fld
variable {F : Type} [Fld F]
theorem one_ne : (1 : F) ≠ 0 := by
  have := nc_ne (F := F) 0
  intro h; apply this; show (0 : F) + 1 = 0; rw [zero_add, h]
theorem cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := mul_inv a ha
  have e : ∀ b, inv a * (a * b) = b := fun b => lc h1 b (by cring)
  rw [← e b, h, e]
theorem mul_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  hb (cancel ha (by rw [h, mul_zero]))
theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  (Classical.em (a = 0)).imp id fun ha => cancel ha (by rw [h, mul_zero])
theorem pw_ne {a : F} (ha : a ≠ 0) : ∀ n : Nat, pw a n ≠ 0
  | 0 => one_ne
  | n + 1 => mul_ne (pw_ne ha n) ha
theorem neg_ne {a : F} (ha : a ≠ 0) : -a ≠ 0 := fun h => ha (by rw [← neg_neg a, h, neg_zero])
theorem inv_ne {a : F} (ha : a ≠ 0) : inv a ≠ 0 := fun h => one_ne (F := F) (by
  rw [← mul_inv a ha, h, mul_zero])
theorem nc_ne' {n : Nat} (h : 0 < n) : (nc n : F) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact nc_ne m
theorem sub_ne {a b : F} (h : a ≠ b) : a - b ≠ 0 := fun e => h (lc e 1 (by cring))
end Fld
end RelRoots
