module

public import PairLab.FiveBase
public import PairLab.FrameMatrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
Selecting the first three frame columns in period coordinates.
The maximum is found on a finite generating list: the cell representatives
and the three coordinate vectors. Cramer's rule then gives the full bound
for all translates. The same multiples of five can be added to the three
diagonal coordinates without changing that maximum.
-/
namespace PairLab.FiveBasis
open Geometry Matrix
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev QVec := Fin 3 → ℚ
abbrev QMat := FrameMatrix.QMat
abbrev Projection := ℝ →ₗ[ℚ] ℚ

theorem projection_exists : ∃ π : Projection, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

def project (π : Projection) : Space →ₗ[ℚ] QVec where
  toFun x i := π (x i)
  map_add' x y := funext fun i => map_add π (x i) (y i)
  map_smul' c x := funext fun i => map_smul π c (x i)

def columns (π : Projection) (u : Fin 3 → Space) : QMat :=
  Matrix.of fun i j => project π (u j) i

def axis (i : Fin 3) : Space := Pi.single i 1

theorem project_embed {π : Projection} (hp : π 1 = 1) (r : Lattice) (i : Fin 3) :
    project π (embed r) i = (r i : ℚ) := by
  change π (r i : ℝ) = _
  simpa [hp] using map_zsmul π (r i) (1 : ℝ)

theorem project_axis {π : Projection} (hp : π 1 = 1) (i : Fin 3) :
    project π (axis i) = Pi.single i 1 := by
  funext j
  change π ((Pi.single i 1 : Space) j) = _
  by_cases h : j = i <;> simp [h, hp]

theorem columns_axis {π : Projection} (hp : π 1 = 1) : columns π axis = 1 := by
  ext i j
  rw [columns, Matrix.of_apply, project_axis hp, Pi.single_apply, Matrix.one_apply]

theorem project_mulVec (π : Projection) (A : QMat) (x : Space) :
    project π ((Rat.castHom ℝ).mapMatrix A *ᵥ x) = A *ᵥ project π x := by
  funext i
  change π (∑ j, (A i j : ℝ) * x j) = ∑ j, A i j * π (x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Rat.smul_def, Rat.cast_id, smul_eq_mul] using π.map_smul (A i j) (x j)

theorem columns_update (π : Projection) (u : Fin 3 → Space) (j : Fin 3) (x : Space) :
    columns π (Function.update u j x) = (columns π u).updateCol j (project π x) := by
  ext i k
  by_cases he : k = j
  · subst k
    simp [columns]
  · simp [columns, he]

theorem det_mem (M : QMat) (hm : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  let A : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have he : R.subtype.mapMatrix A = M := rfl
  rw [← he, ← RingHom.map_det]
  exact A.det.property

/-- Replacing one column by a tested vector gives exactly its Cramer
numerator. Maximality bounds every resulting coordinate by one at 5. -/
theorem cramer_mem {M : QMat} (nz : M.det ≠ 0) (x : QVec)
    (bound : ∀ j, padicNorm 5 (M.updateCol j x).det ≤ padicNorm 5 M.det) :
    ∀ j, (M⁻¹ *ᵥ x) j ∈ R := by
  intro j
  have h := congrFun (M.det_smul_inv_mulVec_eq_cramer x (isUnit_iff_ne_zero.mpr nz)) j
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at h
  have he := bound j
  rw [← h, padicNorm.mul] at he
  apply (mem_R_norm _).mpr
  exact le_of_mul_le_mul_left (he.trans_eq (mul_one _).symm)
    (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero nz)))

variable {B : Type} (a : B → Space)

def generator : B ⊕ Fin 3 → Space := Sum.elim a axis

theorem axis_mem (h₀ : 0 ∈ CommonRead.points a) (i : Fin 3) :
    axis i ∈ CommonRead.points a := by
  have he : embed (Pi.single i 1) = axis i := by
    funext j
    by_cases h : j = i <;> simp [embed, axis, h]
  simpa only [zero_add, he] using (CommonRead.periodic a 0 (Pi.single i 1)).mpr h₀

theorem generator_mem (h₀ : 0 ∈ CommonRead.points a) (j : B ⊕ Fin 3) :
    generator a j ∈ CommonRead.points a := by
  cases j with
  | inl b => exact ⟨b, 0, by simp [generator, show embed 0 = 0 by funext i; simp [embed]]⟩
  | inr i => exact axis_mem a h₀ i

structure Maximal (π : Projection) (u : Fin 3 → Space) : Prop where
  inside : ∀ i, u i ∈ CommonRead.points a
  nonzero : (columns π u).det ≠ 0
  bound : ∀ v : Fin 3 → Space, (∀ i, v i ∈ CommonRead.points a) →
    padicNorm 5 (columns π v).det ≤ padicNorm 5 (columns π u).det

private theorem replace_inside {u : Fin 3 → Space} (hu : ∀ i, u i ∈ CommonRead.points a)
    {x : Space} (hx : x ∈ CommonRead.points a) (j : Fin 3) :
    ∀ i, Function.update u j x i ∈ CommonRead.points a := by
  intro i
  by_cases h : i = j
  · subst i; simpa only [Function.update_self] using hx
  · rw [Function.update_of_ne h]; exact hu _

theorem Maximal.coordinates {a : B → Space} {π : Projection} {u : Fin 3 → Space}
    (h : Maximal a π u) (x : Space) (hx : x ∈ CommonRead.points a) :
    ∀ i, ((columns π u)⁻¹ *ᵥ project π x) i ∈ R := by
  apply cramer_mem h.nonzero
  intro i
  rw [← columns_update]
  exact h.bound _ (replace_inside a h.inside hx i)

private theorem extend_generators {π : Projection} (hp : π 1 = 1)
    (M : QMat) (ok : ∀ t i, (M⁻¹ *ᵥ project π (generator a t)) i ∈ R)
    (x : Space) (hx : x ∈ CommonRead.points a) :
    ∀ i, (M⁻¹ *ᵥ project π x) i ∈ R := by
  have hm (i j : Fin 3) : M⁻¹ i j ∈ R := by
    have hj := ok (.inr j) i
    change (M⁻¹ *ᵥ project π (axis j)) i ∈ R at hj
    rw [project_axis hp, mulVec_single_one] at hj
    exact hj
  obtain ⟨b, r, rfl⟩ := hx
  intro i
  rw [map_add, mulVec_add, Pi.add_apply]
  refine R.add_mem (ok (.inl b) i) ?_
  rw [mulVec_apply_eq_sum]
  apply R.sum_mem
  intro j _
  rw [project_embed hp]
  exact R.mul_mem (hm i j) ((mem_R_norm _).mpr (padicNorm.of_int _))

theorem det_bound {M N : QMat} (hn : M.det ≠ 0)
    (h : ∀ i j, (M⁻¹ * N) i j ∈ R) :
    padicNorm 5 N.det ≤ padicNorm 5 M.det := by
  have hb := (mem_R_norm _).mp (det_mem _ h)
  have he : M * (M⁻¹ * N) = N := by
    rw [← mul_assoc, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hn), one_mul]
  calc
    _ = padicNorm 5 (M * (M⁻¹ * N)).det := by rw [he]
    _ ≤ _ := by
      rw [det_mul, padicNorm.mul]
      exact mul_le_of_le_one_right (padicNorm.nonneg _) hb

/-- A maximum over the finite list of generators is a maximum over
the entire infinite periodic pattern. -/
theorem maximize [Fintype B] (h₀ : 0 ∈ CommonRead.points a)
    {π : Projection} (hp : π 1 = 1) :
    ∃ u, Maximal a π u := by
  let val (j : Fin 3 → B ⊕ Fin 3) := padicNorm 5 (columns π (generator a ∘ j)).det
  obtain ⟨j, _, best⟩ := Finset.exists_max_image Finset.univ val Finset.univ_nonempty
  let u := generator a ∘ j
  have nz : (columns π u).det ≠ 0 := by
    have he := best Sum.inr (Finset.mem_univ _)
    change padicNorm 5 (columns π axis).det ≤ padicNorm 5 (columns π u).det at he
    intro hn
    rw [columns_axis hp, det_one, padicNorm.one, hn, padicNorm.zero] at he
    exact (not_le.mpr zero_lt_one) he
  have ok (t : B ⊕ Fin 3) : ∀ i, ((columns π u)⁻¹ *ᵥ project π (generator a t)) i ∈ R := by
    apply cramer_mem nz
    intro i
    have he : generator a ∘ Function.update j i t =
        Function.update u i (generator a t) := by
      funext k
      by_cases e : k = i <;> simp [u, e]
    have h := best (Function.update j i t) (Finset.mem_univ _)
    unfold val at h
    rw [he, columns_update] at h
    exact h
  refine ⟨u, fun i => generator_mem a h₀ (j i), nz, ?_⟩
  intro v hv
  apply det_bound nz
  intro i k
  exact extend_generators a hp _ ok _ (hv k) i

/-! ## A simultaneous diagonal shift preserves maximality -/

def shifted (u : Fin 3 → Space) (t : ℤ) : Fin 3 → Space :=
  fun j => u j + (5*t : ℤ) • axis j

private theorem axis_translate (t : ℤ) (j : Fin 3) :
    (5*t : ℤ) • axis j = embed (Pi.single j (5*t)) := by
  funext k
  by_cases h : k = j <;> simp [axis, embed, h, zsmul_eq_mul]

theorem Maximal.shift_one {a : B → Space} {π : Projection} {u : Fin 3 → Space}
    (h : Maximal a π u) (h₀ : 0 ∈ CommonRead.points a) (t : ℤ) (j : Fin 3) :
    Maximal a π (Function.update u j (shifted u t j)) := by
  have ha := axis_mem a h₀ j
  have hin : shifted u t j ∈ CommonRead.points a := by
    unfold shifted
    rw [axis_translate, CommonRead.periodic]
    exact h.inside j
  let A := columns π u
  let c : ℚ := ((5*t : ℤ) : ℚ)
  let d := (A.updateCol j (project π (axis j))).det
  have lt : padicNorm 5 c < 1 :=
    (padicNorm.int_lt_one_iff (p := 5) (5*t)).mpr (dvd_mul_right 5 t)
  have hd : padicNorm 5 d ≤ padicNorm 5 A.det := by
    have hh := h.bound _ (replace_inside a h.inside ha j)
    rw [columns_update] at hh
    exact hh
  have pos : 0 < padicNorm 5 A.det :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero h.nonzero))
  have small : padicNorm 5 (c*d) < padicNorm 5 A.det := by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_left hd (padicNorm.nonneg _)).trans_lt
      (mul_lt_of_lt_one_left pos lt)
  have old : A.updateCol j (project π (u j)) = A := updateCol_eq_self A j
  have eq : (columns π (Function.update u j (shifted u t j))).det = A.det + c*d := by
    rw [columns_update, shifted, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ,
      det_updateCol_add, det_updateCol_smul]
    exact congrArg (fun M : QMat => M.det + c*d) old
  have same : padicNorm 5 (columns π (Function.update u j (shifted u t j))).det =
      padicNorm 5 A.det := by
    rw [eq, padicNorm.add_eq_max_of_ne small.ne', max_eq_left small.le]
  refine ⟨replace_inside a h.inside hin j, ?_, fun v hv => (h.bound v hv).trans_eq same.symm⟩
  intro hz
  rw [hz, padicNorm.zero] at same
  exact pos.ne same

theorem Maximal.shift {a : B → Space} {π : Projection} {u : Fin 3 → Space}
    (h : Maximal a π u) (h₀ : 0 ∈ CommonRead.points a) (t : ℤ) :
    Maximal a π (shifted u t) := by
  let stage (S : Finset (Fin 3)) (i : Fin 3) := if i ∈ S then shifted u t i else u i
  have best (S : Finset (Fin 3)) : Maximal a π (stage S) := by
    induction S using Finset.induction_on with
    | empty => simpa [stage] using h
    | @insert j S hj ih =>
      have he : stage (insert j S) =
          Function.update (stage S) j (shifted (stage S) t j) := by
        funext i
        by_cases e : i = j <;> simp [stage, shifted, e, hj]
      rw [he]
      exact ih.shift_one h₀ t j
  simpa [stage] using best Finset.univ

/-- The real determinant is a monic cubic evaluated at 5t. Its exceptional
integer parameters form a finite set, independent of the projection. -/
theorem full_rank_shift (u : Fin 3 → Space) (bound : ℤ) :
    ∃ t : ℤ, bound < t ∧ LinearIndependent ℝ (shifted u t) := by
  let M : FifthPoint.Transform := Matrix.of fun i j => u j i
  let f (t : ℤ) : ℝ := ((5*t : ℤ) : ℝ)
  have hf : Function.Injective f := by
    intro s t he
    have : 5*s = 5*t := Int.cast_injective (α := ℝ) he
    omega
  have bad := (Polynomial.finite_setOfPred_isRoot
    ((-M).charpoly_monic.ne_zero)).preimage hf.injOn
  obtain ⟨t, ht, fresh⟩ := (Set.Ioi_infinite bound).exists_notMem_finite bad
  have hdet : (-M).charpoly.eval (f t) ≠ 0 := fresh
  rw [Matrix.eval_charpoly, sub_neg_eq_add] at hdet
  have he : (Matrix.scalar _ (f t) + M).col = shifted u t := by
    funext j i
    by_cases h : i = j <;> simp [Matrix.col, Matrix.scalar_apply, M, shifted, axis, f, h,
      zsmul_eq_mul, add_comm]
  refine ⟨t, ht, ?_⟩
  rw [← he, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr hdet

/-- The first three non-root points can be chosen simultaneously
independent in real space and maximal in the projected 5-adic norm. -/
theorem choose_maximal [Fintype B] (h₀ : 0 ∈ CommonRead.points a)
    {π : Projection} (hp : π 1 = 1) :
    ∃ u : Fin 3 → Space, Maximal a π u ∧ LinearIndependent ℝ u := by
  obtain ⟨u, hu⟩ := maximize a h₀ hp
  obtain ⟨t, _, ht⟩ := full_rank_shift u 0
  exact ⟨shifted u t, hu.shift h₀ t, ht⟩

theorem choose_basis [Fintype B] (h₀ : 0 ∈ CommonRead.points a) :
    ∃ (π : Projection) (u : Fin 3 → Space), π 1 = 1 ∧
      (∀ i, u i ∈ CommonRead.points a) ∧ LinearIndependent ℝ u ∧
      (columns π u).det ≠ 0 ∧ ∀ x ∈ CommonRead.points a, ∀ i,
        ((columns π u)⁻¹ *ᵥ project π x) i ∈ R := by
  obtain ⟨π, hp⟩ := projection_exists
  obtain ⟨u, hu, lin⟩ := choose_maximal a h₀ hp
  exact ⟨π, u, hp, hu.inside, lin, hu.nonzero, hu.coordinates⟩

/-! ## The same integral structure for every direction of the frame -/

variable {a} {π : Projection} {u : Fin 3 → Space}

theorem Maximal.generates (h : Maximal a π u) (x : Space) (hx : x ∈ CommonRead.points a) :
    ∃! z : Fin 3 → R, columns π u *ᵥ (fun i => (z i : ℚ)) = project π x := by
  let A := columns π u
  let z (i : Fin 3) : R := ⟨(A⁻¹ *ᵥ project π x) i, h.coordinates x hx i⟩
  have nz : IsUnit A.det := isUnit_iff_ne_zero.mpr h.nonzero
  refine ⟨z, ?_, ?_⟩
  · change A *ᵥ (A⁻¹ *ᵥ project π x) = _
    rw [mulVec_mulVec, A.mul_nonsing_inv nz, Matrix.one_mulVec]
  intro w hw
  funext i
  apply Subtype.ext
  change (w i : ℚ) = (A⁻¹ *ᵥ project π x) i
  rw [← hw, mulVec_mulVec, A.nonsing_inv_mul nz, Matrix.one_mulVec]

theorem Maximal.conjugate_mem (h : Maximal a π u) {x : Space} {A : QMat}
    (fit : FifthPoint.Fits (CommonRead.points a) (FrameMatrix.four u)
      ((Rat.castHom ℝ).mapMatrix A) x) :
    ∀ i j, ((columns π u)⁻¹ * A * columns π u) i j ∈ R := by
  have root : x ∈ CommonRead.points a := by simpa using fit 0 (Set.mem_insert _ _)
  intro i j
  have he := fit (u j) (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  have hd := R.sub_mem (h.coordinates _ he i) (h.coordinates x root i)
  rw [map_add, project_mulVec, mulVec_add, Pi.add_apply, add_sub_cancel_left,
    mulVec_mulVec] at hd
  exact hd

abbrev IntegralMatrix := Matrix (Fin 3) (Fin 3) R

theorem Maximal.conjugate_unit (h : Maximal a π u) {x : Space} {A : QMat}
    (fit : FifthPoint.Fits (CommonRead.points a) (FrameMatrix.four u)
      ((Rat.castHom ℝ).mapMatrix A) x) (det : A.det ^ 2 = 1) :
    ∃ M : IntegralMatrix, IsUnit M ∧
      R.subtype.mapMatrix M = (columns π u)⁻¹ * A * columns π u := by
  let B := columns π u
  let M : IntegralMatrix := Matrix.of fun i j =>
    ⟨(B⁻¹ * A * B) i j, h.conjugate_mem fit i j⟩
  have hm : R.subtype.mapMatrix M = B⁻¹ * A * B := rfl
  have ub : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h.nonzero)
  have ds : M.det ^ 2 = 1 := by
    apply Subtype.ext
    change R.subtype (M.det ^ 2) = R.subtype 1
    rw [map_pow, map_one, RingHom.map_det, hm, Matrix.det_conj' ub, det]
  exact ⟨M, (Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.of_pow_eq_one ds (by decide)), hm⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All signed rigid realizations of this same five-point frame have
integral invertible matrices after the same rational change of basis. -/
theorem choose_frame [Fintype B] (L : Module.Basis (Fin 3) ℝ E) (a : B → Space)
    (h₀ : 0 ∈ CommonRead.points a) (N : ℤ) :
    ∃ (π : Projection) (u : Fin 3 → Space) (t : ℤ), π 1 = 1 ∧ Maximal a π u ∧
      LinearIndependent ℝ u ∧ N < t ∧ (FrameMatrix.five u t).ncard = 5 ∧
      FrameMatrix.five u t ⊆ CommonRead.points a ∧
      (FrameMatrix.placements L a (FrameMatrix.five u t)).Finite ∧
      (FrameMatrix.views L a (FrameMatrix.five u t)).Finite ∧
      ∀ g ∈ FrameMatrix.directions L a (FrameMatrix.five u t),
        ∃ (A : QMat) (M : IntegralMatrix), (Rat.castHom ℝ).mapMatrix A = FrameMatrix.matrix L g ∧
          IsUnit M ∧ R.subtype.mapMatrix M = (columns π u)⁻¹ * A * columns π u := by
  obtain ⟨π, hp⟩ := projection_exists
  obtain ⟨u, hu, lin⟩ := choose_maximal a h₀ hp
  obtain ⟨t, ht, card, inside, place, views, rat⟩ :=
    FrameMatrix.choose_frame L a lin h₀ hu.inside N
  refine ⟨π, u, t, hp, hu, lin, ht, card, inside, place, views, ?_⟩
  intro g hg
  obtain ⟨A, he⟩ := (FrameMatrix.rational_iff _).mp (rat g hg).1
  have det : A.det ^ 2 = 1 := by
    apply Rat.cast_injective (α := ℝ)
    change (Rat.castHom ℝ) (A.det ^ 2) = (Rat.castHom ℝ) 1
    rw [map_pow, map_one, RingHom.map_det, he, ← sq_abs, FrameMatrix.det_abs, one_pow]
  obtain ⟨x, hx⟩ := hg
  have fit : FifthPoint.Fits (CommonRead.points a) (FrameMatrix.four u)
      ((Rat.castHom ℝ).mapMatrix A) x := by
    rw [he]
    exact fun v hv => hx v (Set.mem_insert_of_mem _ hv)
  obtain ⟨M, un, val⟩ := hu.conjugate_unit fit det
  exact ⟨A, M, he, un, val⟩

end
end PairLab.FiveBasis
