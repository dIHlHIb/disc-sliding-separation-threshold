import RelRoots.Ring
namespace RelRoots
open CRing
section
variable {R : Type} [CRing R] {α : Type}

/-- The sum of `f a` over a list. -/
def sumL (f : α → R) : List α → R
  | [] => 0
  | a :: l => f a + sumL f l

/-- The product of `f a` over a list. -/
def prodL (f : α → R) : List α → R
  | [] => 1
  | a :: l => f a * prodL f l
theorem pw_add (a : R) (m n : Nat) : pw a (m + n) = pw a m * pw a n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => show pw a (m + n) * a = pw a m * (pw a n * a); rw [ih, mul_assoc]
theorem pw_mul (a b : R) (n : Nat) : pw (a * b) n = pw a n * pw b n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => show pw (a*b) n * (a*b) = pw a n * a * (pw b n * b); rw [ih]; cring
theorem pw_one (n : Nat) : pw (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show pw 1 n * 1 = _; rw [ih, mul_one]
theorem pw_pw (a : R) (m n : Nat) : pw a (m * n) = pw (pw a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, pw_add, ih]; rfl
end
end RelRoots
