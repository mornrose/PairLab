module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section
namespace PairLab.FiveBasis
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The rational numbers integral at 5, as a concrete subring of ℚ. -/
def R : Subring ℚ where
  carrier := {x | padicNorm 5 x ≤ 1}
  zero_mem' := by simp
  one_mem' := (padicNorm.one (p := 5)).le
  add_mem' := fun ha hb => padicNorm.nonarchimedean.trans (max_le ha hb)
  neg_mem' := by
    intro a ha
    change padicNorm 5 (-a) ≤ 1
    rwa [padicNorm.neg]
  mul_mem' := by
    intro a b ha hb
    change padicNorm 5 (a*b) ≤ 1
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) hb).trans ha

theorem mem_R_norm (x : ℚ) : x ∈ R ↔ padicNorm 5 x ≤ 1 := Iff.rfl

theorem mem_R (x : ℚ) : x ∈ R ↔ ¬ 5 ∣ x.den := by
  rw [mem_R_norm]
  have eq : padicNorm 5 x = padicNorm 5 x.num / padicNorm 5 x.den := by
    rw [← padicNorm.div, Rat.num_div_den]
  rw [eq, div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm
    (padicNorm.ne_zero (Nat.cast_ne_zero.mpr x.den_nz)))), one_mul]
  constructor
  · intro h hd
    have hnum := (padicNorm.int_lt_one_iff (p := 5) x.num).mp
      (h.trans_lt ((padicNorm.nat_lt_one_iff (p := 5) x.den).mpr hd))
    obtain ⟨t, ht⟩ := hnum
    have hd' : 5 ∣ x.num.natAbs := by rw [ht, Int.natAbs_mul]; exact dvd_mul_right _ _
    exact (by decide : ¬ 5 ∣ 1) (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd' hd)
  · intro h
    rw [(padicNorm.nat_eq_one_iff _).mpr h]
    exact padicNorm.of_int _

end
end PairLab.FiveBasis
