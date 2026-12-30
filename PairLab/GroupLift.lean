module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
Extending a faithful integral group-ring action to rational coefficients
inside a division ring. All denominator clearing is on finite support
and involves only central scalars.
-/
namespace PairLab.GroupLift
open scoped Classical
noncomputable section

variable {H R D : Type*}

theorem clear (c : H →₀ ℚ) :
    ∃ (n : ℕ) (_ : 0 < n) (d : H →₀ ℤ), d.support ⊆ c.support ∧
      ∀ h, (d h : ℚ) = (n : ℚ) * c h := by
  let n := ∏ h ∈ c.support, (c h).den
  have hn : 0 < n := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_nz _)
  have scale (h : H) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) * c h := by
    by_cases hh : c h = 0
    · exact ⟨0, by simp [hh]⟩
    have hd : (c h).den ∣ n :=
      Finset.dvd_prod_of_mem (fun x => (c x).den) (Finsupp.mem_support_iff.mpr hh)
    obtain ⟨m, hm⟩ := hd
    refine ⟨(c h).num * (m : ℤ), ?_⟩
    rw [hm, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num,
      mul_comm _ (c h), mul_assoc]
  choose d hd using scale
  have sub (h : H) (hh : d h ≠ 0) : h ∈ c.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have h0 := hd h
    rw [hz, mul_zero] at h0
    exact hh (Int.cast_eq_zero.mp h0)
  exact ⟨n, hn, Finsupp.onFinset c.support d sub, Finsupp.support_onFinset_subset, hd⟩

variable [Group H] [Ring R] [DivisionRing D]

/-- The relation supported at the identity detects the characteristic. -/
theorem char_zero (f : H →* R)
    (ind : ∀ c : H →₀ ℤ, c.sum (fun h n => n • f h) = 0 → c = 0) : CharZero R := by
  apply charZero_of_inj_zero
  intro n hn
  have h := ind (Finsupp.single 1 (n : ℤ)) (by
    rw [Finsupp.sum_single_index (by simp), map_one, zsmul_eq_mul, mul_one, Int.cast_natCast, hn])
  simpa using DFunLike.congr_fun h 1

theorem lift (f : H →* R)
    (ind : ∀ c : H →₀ ℤ, c.sum (fun h n => n • f h) = 0 → c = 0)
    (e : R →+* D) (he : Function.Injective e) :
    ∃ l : MonoidAlgebra ℚ H →+* D, Function.Injective l ∧
      ∀ h, l (MonoidAlgebra.single h 1) = e (f h) := by
  let : CharZero D := (RingHom.charZero_iff he).mp (char_zero f ind)
  let F := e.toMonoidHom.comp f
  let l := MonoidAlgebra.lift ℚ D H F
  have zero (x : MonoidAlgebra ℚ H) (hx : l x = 0) : x = 0 := by
    obtain ⟨n, hn, d, hs, hd⟩ := clear x.coeff
    have hsum : d.sum (fun h m => m • f h) = 0 := by
      apply he
      rw [map_zero, Finsupp.sum_of_support_subset d hs _ (by simp), map_sum]
      calc
        _ = algebraMap ℚ D (n : ℚ) * l x := by
          rw [show l x = _ from MonoidAlgebra.lift_apply' F x, Finsupp.sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          rw [map_zsmul, zsmul_eq_mul, ← mul_assoc, ← map_mul, ← hd, map_intCast]
          rfl
        _ = 0 := by rw [hx, mul_zero]
    have hd0 := ind d hsum
    apply MonoidAlgebra.coeff_eq_zero.mp
    ext h
    have hh := hd h
    rw [hd0, zero_apply, Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨l.toRingHom, ?_, ?_⟩
  · intro x y h
    exact sub_eq_zero.mp (zero (x - y) (by rw [map_sub, show l x = l y from h, sub_self]))
  · intro h
    change MonoidAlgebra.lift ℚ D H F (MonoidAlgebra.single h 1) = F h
    rw [MonoidAlgebra.lift_single, one_smul]

end
end PairLab.GroupLift
