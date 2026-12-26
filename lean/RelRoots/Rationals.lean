import RelRoots.Order
/-!
# The rational numbers

Lean's core library has no theory of rational numbers. This file constructs them as
fractions `a / b` of integers with `b > 0`, up to `a d = c b`.
-/
namespace RelRoots
open CRing

instance : CRing Int where
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  sub_eq _ _ := Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add

/-- Fractions. -/
structure Frac where
  a : Int
  b : Int
  pos : 0 < b

namespace Frac
def rel (p q : Frac) : Prop := p.a * q.b = q.a * p.b
theorem rel_trans {p q r : Frac} (h : rel p q) (h' : rel q r) : rel p r := by
  unfold rel at *
  apply Int.eq_of_mul_eq_mul_right (a := q.b) (by have := q.pos; omega)
  exact lc h r.b (lc h' p.b (by cring))
instance setoid : Setoid Frac := ⟨rel, fun _ => rfl, fun h => h.symm, rel_trans⟩

def add (p q : Frac) : Frac := ⟨p.a * q.b + q.a * p.b, p.b * q.b, Int.mul_pos p.pos q.pos⟩
def mul (p q : Frac) : Frac := ⟨p.a * q.a, p.b * q.b, Int.mul_pos p.pos q.pos⟩
def neg (p : Frac) : Frac := ⟨-p.a, p.b, p.pos⟩
def le (p q : Frac) : Prop := p.a * q.b ≤ q.a * p.b
theorem le_congr {p q p' q' : Frac} (hp : rel p p') (hq : rel q q') (h : le p q) : le p' q' := by
  unfold rel le at *
  have hd := Int.mul_pos p.pos q.pos
  have hd' := Int.mul_pos p'.pos q'.pos
  apply Int.le_of_mul_le_mul_right (a := p.b * q.b) _ hd
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd')
  have e1 : p'.a * q'.b * (p.b * q.b) = p.a * q.b * (p'.b * q'.b) := lc hp (-(q'.b * q.b)) (by cring)
  have e2 : q'.a * p'.b * (p.b * q.b) = q.a * p.b * (p'.b * q'.b) := lc hq (-(p'.b * p.b)) (by cring)
  rw [e1, e2]; exact h1
def inv (p : Frac) : Frac :=
  if h : 0 < p.a then ⟨p.b, p.a, h⟩ else if h' : p.a < 0 then ⟨-p.b, -p.a, by omega⟩ else ⟨0, 1, by omega⟩
end Frac

/-- The rational numbers. -/
def Q : Type := Quotient Frac.setoid

namespace Q
def mk (p : Frac) : Q := Quotient.mk Frac.setoid p
def add : Q → Q → Q := Quotient.lift₂ (fun p q => (mk (Frac.add p q))) (by
  intro p q p' q' h h'
  apply Quotient.sound
  have h : p.a * p'.b = p'.a * p.b := h
  have h' : q.a * q'.b = q'.a * q.b := h'
  show (p.a * q.b + q.a * p.b) * (p'.b * q'.b) = (p'.a * q'.b + q'.a * p'.b) * (p.b * q.b)
  exact lc h (q.b * q'.b) (lc h' (p.b * p'.b) (by cring)))
def mul : Q → Q → Q := Quotient.lift₂ (fun p q => (mk (Frac.mul p q))) (by
  intro p q p' q' h h'
  apply Quotient.sound
  have h : p.a * p'.b = p'.a * p.b := h
  have h' : q.a * q'.b = q'.a * q.b := h'
  show (p.a * q.a) * (p'.b * q'.b) = (p'.a * q'.a) * (p.b * q.b)
  exact lc h (q.a * q'.b) (lc h' (p'.a * p.b) (by cring)))
def neg : Q → Q := Quotient.lift (fun p => (mk (Frac.neg p))) (by
  intro p p' h
  apply Quotient.sound
  have h : p.a * p'.b = p'.a * p.b := h
  show -p.a * p'.b = -p'.a * p.b
  exact lc h (-1) (by cring))
def le : Q → Q → Prop := Quotient.lift₂ Frac.le (by
  intro p q p' q' h h'
  exact propext ⟨Frac.le_congr h h', Frac.le_congr h.symm h'.symm⟩)

instance : CRing Q where
  zero := (mk (⟨0, 1, by omega⟩))
  one := (mk (⟨1, 1, by omega⟩))
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  add_assoc := by
    intro a b c
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i p q r
    apply Quotient.sound
    show ((p.a * q.b + q.a * p.b) * r.b + r.a * (p.b * q.b)) * (p.b * (q.b * r.b)) =
      (p.a * (q.b * r.b) + (q.a * r.b + r.a * q.b) * p.b) * (p.b * q.b * r.b)
    cring
  add_comm := by
    intro a b
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i p q
    apply Quotient.sound
    show (p.a * q.b + q.a * p.b) * (q.b * p.b) = (q.a * p.b + p.a * q.b) * (p.b * q.b)
    cring
  add_zero := by
    intro a
    induction a using Quotient.ind
    rename_i p
    apply Quotient.sound
    show (p.a * 1 + 0 * p.b) * p.b = p.a * (p.b * 1)
    cring
  add_neg := by
    intro a
    induction a using Quotient.ind
    rename_i p
    apply Quotient.sound
    show (p.a * p.b + -p.a * p.b) * 1 = 0 * (p.b * p.b)
    cring
  sub_eq _ _ := rfl
  mul_assoc := by
    intro a b c
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i p q r
    apply Quotient.sound
    show (p.a * q.a * r.a) * (p.b * (q.b * r.b)) = (p.a * (q.a * r.a)) * (p.b * q.b * r.b)
    cring
  mul_comm := by
    intro a b
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i p q
    apply Quotient.sound
    show (p.a * q.a) * (q.b * p.b) = (q.a * p.a) * (p.b * q.b)
    cring
  mul_one := by
    intro a
    induction a using Quotient.ind
    rename_i p
    apply Quotient.sound
    show (p.a * 1) * p.b = p.a * (p.b * 1)
    cring
  mul_add := by
    intro a b c
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i p q r
    apply Quotient.sound
    show (p.a * (q.a * r.b + r.a * q.b)) * (p.b * q.b * (p.b * r.b)) =
      (p.a * q.a * (p.b * r.b) + p.a * r.a * (p.b * q.b)) * (p.b * (q.b * r.b))
    cring

theorem nc_mk : ∀ n : Nat, (nc n : Q) = (mk (⟨n, 1, by omega⟩))
  | 0 => rfl
  | n + 1 => by
    show nc n + 1 = _
    rw [nc_mk n]
    apply Quotient.sound
    show ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1)
    omega

open Classical in
noncomputable instance : OField Q where
  inv a := if h : ∃ b, a * b = 1 then h.choose else 0
  mul_inv := by
    intro a ha
    have : ∃ b, a * b = 1 := by
      induction a using Quotient.ind
      rename_i p
      refine ⟨(mk (Frac.inv p)), Quotient.sound ?_⟩
      show (p.a * p.inv.a) * 1 = 1 * (p.b * p.inv.b)
      unfold Frac.inv
      by_cases h : 0 < p.a
      · rw [dif_pos h]; show p.a * p.b * 1 = 1 * (p.b * p.a); cring
      · by_cases h' : p.a < 0
        · rw [dif_neg h, dif_pos h']; show p.a * -p.b * 1 = 1 * (p.b * -p.a); cring
        · exfalso; apply ha
          apply Quotient.sound
          show p.a * 1 = 0 * p.b
          rw [show p.a = 0 by omega]; cring
    show a * (if h : ∃ b, a * b = 1 then h.choose else 0) = 1
    rw [dif_pos this]; exact this.choose_spec
  nc_ne := by
    intro n h
    rw [nc_mk] at h
    have h : ((n + 1 : Nat) : Int) * 1 = 0 * 1 := Quotient.exact h
    omega
  le := le
  le_total := by
    intro a b
    induction a using Quotient.ind; induction b using Quotient.ind
    exact Int.le_total _ _
  le_trans := by
    intro a b c
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i p q r
    intro (h : p.a * q.b ≤ q.a * p.b) (h' : q.a * r.b ≤ r.a * q.b)
    show p.a * r.b ≤ r.a * p.b
    apply Int.le_of_mul_le_mul_right (a := q.b) _ q.pos
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt r.pos)
    have h2 := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt p.pos)
    have e1 : p.a * r.b * q.b = p.a * q.b * r.b := by cring
    have e2 : r.a * p.b * q.b = r.a * q.b * p.b := by cring
    have e3 : q.a * p.b * r.b = q.a * r.b * p.b := by cring
    rw [e1, e2]; omega
  le_antisymm := by
    intro a b
    induction a using Quotient.ind; induction b using Quotient.ind
    intro h h'
    exact Quotient.sound (Int.le_antisymm h h')
  add_le := by
    intro a b c
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i p q r
    intro (h : p.a * q.b ≤ q.a * p.b)
    show (p.a * r.b + r.a * p.b) * (q.b * r.b) ≤ (q.a * r.b + r.a * q.b) * (p.b * r.b)
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos r.pos r.pos))
    have e1 : (p.a * r.b + r.a * p.b) * (q.b * r.b) = p.a * q.b * (r.b * r.b) + r.a * p.b * q.b * r.b := by cring
    have e2 : (q.a * r.b + r.a * q.b) * (p.b * r.b) = q.a * p.b * (r.b * r.b) + r.a * p.b * q.b * r.b := by cring
    rw [e1, e2]; omega
  mul_nonneg := by
    intro a b
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i p q
    intro (h : 0 * p.b ≤ p.a * 1) (h' : 0 * q.b ≤ q.a * 1)
    show 0 * (p.b * q.b) ≤ p.a * q.a * 1
    rw [Int.zero_mul, Int.mul_one] at *
    exact Int.mul_nonneg h h'
  arch := by
    intro a
    induction a using Quotient.ind
    rename_i p
    refine ⟨p.a.toNat, ?_⟩
    rw [nc_mk]
    show p.a * 1 ≤ (p.a.toNat : Int) * p.b
    have h1 : p.a ≤ p.a.toNat := Int.self_le_toNat _
    have h2 : (p.a.toNat : Int) * 1 ≤ p.a.toNat * p.b := Int.mul_le_mul_of_nonneg_left (by have := p.pos; omega) (by omega)
    omega
end Q
end RelRoots
