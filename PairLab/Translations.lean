module

public import PairLab.Double
public import PairLab.OddProjection
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PairLab.Slice
open Spectrum

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℚ}

def shift (t : G) (f : G → ℚ) : G → ℚ := fun x => f (x+t)
theorem shift_hat (t : G) (f : G → ℚ) (u : Dual G) :
    fourier (shift t f) u = fourier f u * u (-t) := by
  unfold fourier hat
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp only [Equiv.coe_addRight,shift,mul_assoc,← AddChar.map_add_eq_mul,add_neg_cancel_right]

omit [Fintype G] in
theorem shift_spin (t : G) (h : Spin f) : Spin (shift t f) :=
  fun x => h (x+t)

theorem EqualProducts.shift_right {k : ℕ} (h : EqualProducts f g k) (t : G) :
    EqualProducts f (shift t g) k := by
  intro m hm u hu
  simp only [shift_hat,Finset.prod_mul_distrib, ← AddChar.sum_apply, hu,AddChar.zero_apply,mul_one]
  exact h m hm u hu

theorem normalize (hf : Spin f) (he : EqualProducts f g 8) (rank : Thin (Dual G)) :
    ∃ t : G, ∀ u : Dual G, fourier f u ≠ 0 → ratio f (shift t g) u ^ 2 = 1 := by
  obtain ⟨t,h⟩ := double_lift hf he rank
  refine ⟨t,fun u hu => ?_⟩
  rw [ratio,shift_hat,mul_div_right_comm,show fourier g u / fourier f u = ratio f g u from rfl,
    mul_pow,h u hu,← mul_pow,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,
    one_pow]

abbrev Bit := ZMod 2
def pm (a : Bit) : ℂ := (-1 : ℂ) ^ a.val

theorem pm_zero : pm 0 = 1 := by change (-1:ℂ)^0 = 1; rw [pow_zero]
theorem pm_one : pm 1 = -1 := by change (-1:ℂ)^1 = -1; rw [pow_one]

theorem pm_add (a b : Bit) : pm (a+b) = pm a * pm b := by
  have cases' (x : Bit) : x = 0 ∨ x = 1 := by exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x
  rcases cases' a with rfl | rfl <;> rcases cases' b with rfl | rfl <;>
    simp [pm_zero,pm_one,show (1+1:Bit)=0 by decide]

theorem pm_sign (a : Bit) : pm a = 1 ∨ pm a = -1 := by
  have h : a = 0 ∨ a = 1 := by exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a
  rcases h with rfl | rfl <;> simp [pm_zero,pm_one]

theorem pm_inj : Function.Injective pm := by
  intro a b hab
  have cases' (x : Bit) : x = 0 ∨ x = 1 := by exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x
  rcases cases' a with rfl | rfl <;> rcases cases' b with rfl | rfl <;> norm_num [pm_zero,pm_one] at *

end
end PairLab.Slice
