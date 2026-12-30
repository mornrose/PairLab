module

public import PairLab.Chart
public import PairLab.Scaled

@[expose] public section

/-! The dual linear parts of the left and right translations for the
scaled matrix product. Substitution on a chart is determined by its
values on the coordinate functions. -/

namespace PairLab.Scaled
open Ramified
open scoped Classical
noncomputable section

variable {A : Type} [CommRing A] [Algebra S A] (C : Analytic.Chart ι S A π)

def form (x : ι → S) : A := ∑ i, algebraMap S A (x i) * C.X i

def leftSub (x : ι → S) : A →ₐ[S] A :=
  C.subst (fun i => form C (fun j => star x (Pi.single i 1) j - x j))

def rightSub (y : ι → S) : A →ₐ[S] A :=
  C.subst (fun i => form C (fun j => star (Pi.single i 1) y j - y j))

theorem form_zero : form C 0 = 0 := by simp [form]

theorem form_single (i : ι) : form C (Pi.single i 1) = C.X i := by
  unfold form
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]

def formLinear : (ι → S) →ₗ[S] A where
  toFun := form C
  map_add' := by
    intro x y
    simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [form, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem form_add (x y : ι → S) : form C (x+y) = form C x + form C y :=
  (formLinear C).map_add x y

theorem form_sub (x y : ι → S) : form C (x-y) = form C x - form C y :=
  map_sub (formLinear C) x y

def leftLinear (x : ι → S) : (ι → S) →ₗ[S] (ι → S) where
  toFun y := y + quad x y
  map_add' := by
    intro y z
    rw [quad_add_right]
    abel
  map_smul' := by
    intro a y
    funext i
    simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

def rightLinear (y : ι → S) : (ι → S) →ₗ[S] (ι → S) where
  toFun x := x + quad x y
  map_add' := by
    intro x z
    rw [quad_add_left]
    abel
  map_smul' := by
    intro a x
    funext i
    simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem left_translate (x y : ι → S) : x + leftLinear x y = star x y := by
  change x + (y + quad x y) = (x + y) + quad x y
  rw [add_assoc]

theorem right_translate (x y : ι → S) : y + rightLinear y x = star x y := by
  change y + (x + quad x y) = (x + y) + quad x y
  rw [← add_assoc, add_comm y x]

private theorem subst_form (F : A →ₐ[S] A) (T : (ι → S) →ₗ[S] (ι → S))
    (h : ∀ i, F (C.X i) = form C (T (Pi.single i 1))) (x : ι → S) :
    F (form C x) = form C (T x) := by
  let L := F.toLinearMap.comp (formLinear C)
  let M := (formLinear C).comp T
  have hs (i : ι) : L (Pi.single i 1) = M (Pi.single i 1) := by
    change F (form C (Pi.single i 1)) = form C (T (Pi.single i 1))
    rw [form_single, h]
  have hx : (∑ i, x i • (Pi.single i 1 : ι → S)) = x := by
    funext j
    simp [Pi.single_apply]
  change L x = M x
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hs]

theorem left_form (x y : ι → S) :
    form C x + leftSub C x (form C y) = form C (star x y) := by
  rw [subst_form C (leftSub C x) (leftLinear x) _ y, ← form_add, left_translate]
  intro i
  rw [leftSub, C.subst_X]
  change form C (star x (Pi.single i 1) - x) = _
  rw [← left_translate, add_sub_cancel_left]

theorem right_form (x y : ι → S) :
    form C y + rightSub C y (form C x) = form C (star x y) := by
  rw [subst_form C (rightSub C y) (rightLinear y) _ x, ← form_add, right_translate]
  intro i
  rw [rightSub, C.subst_X]
  change form C (star (Pi.single i 1) y - y) = _
  rw [← right_translate, add_sub_cancel_left]

/-! Associativity of the affine operations implies the composition
identities for their linear parts. -/

theorem left_mul (x y : ι → S) :
    (leftSub C x).comp (leftSub C y) = leftSub C (star x y) := by
  apply C.ext
  intro i
  rw [AlgHom.comp_apply, ← form_single C i]
  apply add_left_cancel (a := form C (star x y))
  rw [left_form C (star x y), ← left_form C x y, add_assoc, ← map_add,
    left_form, left_form, star_assoc]

theorem right_mul (x y : ι → S) :
    (rightSub C y).comp (rightSub C x) = rightSub C (star x y) := by
  apply C.ext
  intro i
  rw [AlgHom.comp_apply, ← form_single C i]
  apply add_left_cancel (a := form C (star x y))
  rw [right_form C _ (star x y), ← right_form C x y, add_assoc, ← map_add,
    right_form, right_form, star_assoc]

theorem left_one : leftSub C 0 = AlgHom.id S A := by
  apply C.ext
  intro i
  rw [AlgHom.id_apply, ← form_single C i]
  simpa only [form_zero, zero_add, zero_star] using left_form C 0 (Pi.single i 1)

theorem right_one : rightSub C 0 = AlgHom.id S A := by
  apply C.ext
  intro i
  rw [AlgHom.id_apply, ← form_single C i]
  simpa only [form_zero, zero_add, star_zero] using right_form C (Pi.single i 1) 0

theorem left_right (x y : ι → S) :
    (leftSub C x).comp (rightSub C y) = (rightSub C y).comp (leftSub C x) := by
  apply C.ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← form_single C i]
  apply add_left_cancel (a := form C (star x y))
  calc
    _ = form C (star x (star (Pi.single i 1) y)) := by
      rw [← left_form C x y, add_assoc, ← map_add, right_form, left_form]
    _ = form C (star (star x (Pi.single i 1)) y) := by rw [star_assoc]
    _ = _ := by
      rw [← right_form C x y, add_assoc, ← map_add, left_form, right_form]

/-! The deviations of both substitutions from the identity are controlled
by the common factor of the quadratic coefficients. -/

theorem form_dvd {n : ℕ} {u : ι → S} (h : ∀ i, π^n ∣ u i) :
    (algebraMap S A π)^n ∣ form C u := by
  rw [← map_pow]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (map_dvd _ (h i)) _

theorem form_correction (x y : ι → S) :
    (algebraMap S A π)^10 ∣ form C (star x y) - (form C x + form C y) := by
  rw [← form_add, ← form_sub]
  exact form_dvd C (u := star x y - (x + y)) (star_sub_dvd x y)

theorem left_var (x : ι → S) (i : ι) :
    (algebraMap S A π)^10 ∣ leftSub C x (C.X i) - C.X i := by
  have h := form_correction C x (Pi.single i 1)
  rw [← left_form, add_sub_add_left_eq_sub, form_single] at h
  exact h

theorem right_var (y : ι → S) (i : ι) :
    (algebraMap S A π)^10 ∣ rightSub C y (C.X i) - C.X i := by
  have h := form_correction C (Pi.single i 1) y
  rw [← right_form, add_comm (form C (Pi.single i 1)) (form C y),
    add_sub_add_left_eq_sub, form_single] at h
  exact h

end
end PairLab.Scaled
