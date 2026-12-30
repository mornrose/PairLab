module

public import PairLab.FiveForm
public import PairLab.FiveBasis
public import PairLab.System

@[expose] public section

/-! From the projected lattice of a five-point frame to the integral
representation used in the index argument. The coordinates on physical
space and on the integral lattice are different. Both are retained. -/

namespace PairLab.FiveSystem
open Matrix Geometry FrameMatrix
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : Module.Basis (Fin 3) ℝ E) (C : QMat)

abbrev Integral := FiveBasis.IntegralMatrix
abbrev RealMat := FifthPoint.Transform

def cast : QMat →+* RealMat := (Rat.castHom ℝ).mapMatrix
def up : Integral →+* RealMat := cast.comp FiveBasis.R.subtype.mapMatrix

theorem up_injective : Function.Injective up := by
  intro A B h
  apply FiveForm.subtype_injective
  exact Matrix.ext fun i j => Rat.cast_injective (α := ℝ) (congrArg (fun M : RealMat => M i j) h)

theorem cast_left (nz : C.det ≠ 0) : cast C⁻¹ * cast C = 1 := by
  rw [← map_mul, C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr nz), map_one]

theorem cast_right (nz : C.det ≠ 0) : cast C * cast C⁻¹ = 1 := by
  rw [← map_mul, C.mul_nonsing_inv (isUnit_iff_ne_zero.mpr nz), map_one]

/-- Isometries whose matrices in the projected basis are invertible
over the concrete ring of rational 5-integers. -/
def motions : Subgroup (Iso E) where
  carrier := {g | ∃ U : Integralˣ, matrix L g * cast C = cast C * up U.val}
  one_mem' := ⟨1, by rw [map_one, one_mul, Units.val_one, map_one, mul_one]⟩
  mul_mem' := by
    rintro g h ⟨U, hu⟩ ⟨V, hv⟩
    refine ⟨U*V, ?_⟩
    rw [map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc, Units.val_mul, map_mul]
  inv_mem' := by
    rintro g ⟨U, hu⟩
    refine ⟨U⁻¹, ?_⟩
    have eq := congrArg (fun A : RealMat => matrix L g⁻¹ * A * up (U⁻¹).val) hu
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at eq
    rw [mul_assoc _ (up U.val), ← map_mul, Units.mul_inv, map_one, mul_one] at eq
    exact eq.symm

theorem neg_mem : LinearIsometryEquiv.neg ℝ ∈ motions L C := by
  refine ⟨-1, ?_⟩
  have hm : matrix L (LinearIsometryEquiv.neg ℝ) = -1 := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [matrix_apply, Matrix.neg_mulVec, Matrix.one_mulVec]
    change L.equivFun (-(L.equivFun.symm x)) = _
    rw [map_neg, LinearEquiv.apply_symm_apply]
  rw [hm, neg_mul, one_mul]
  change _ = cast C * up (-1)
  rw [map_neg, map_one, mul_neg, mul_one]

def underlying (g : motions L C) : Integral := g.property.choose.val

theorem intertwine (g : motions L C) :
    matrix L g.val * cast C = cast C * up (underlying L C g) :=
  g.property.choose_spec

theorem forward (nz : C.det ≠ 0) (g : motions L C) :
    matrix L g.val = cast C * up (underlying L C g) * cast C⁻¹ := by
  rw [← intertwine, mul_assoc, cast_right C nz, mul_one]

theorem backward (nz : C.det ≠ 0) (g : motions L C) :
    up (underlying L C g) = cast C⁻¹ * matrix L g.val * cast C := by
  rw [mul_assoc, intertwine, ← mul_assoc, cast_left C nz, one_mul]

theorem rational (nz : C.det ≠ 0) (g : motions L C) :
    FifthPoint.RationalMatrix (matrix L g.val) := by
  apply (rational_iff _).mpr
  refine ⟨C * FiveBasis.R.subtype.mapMatrix (underlying L C g) * C⁻¹, ?_⟩
  rw [map_mul, map_mul]
  exact (forward L C nz g).symm

def integralAction (nz : C.det ≠ 0) : motions L C →* Integral where
  toFun := underlying L C
  map_one' := by
    apply up_injective
    rw [backward L C nz, Subgroup.coe_one, map_one, mul_one, cast_left C nz, map_one]
  map_mul' g h := by
    apply up_injective
    rw [map_mul, backward L C nz, backward L C nz, backward L C nz, Subgroup.coe_mul, map_mul]
    simp only [mul_assoc, ← mul_assoc (cast C) (cast C⁻¹), cast_right C nz, one_mul]

theorem faithful (nz : C.det ≠ 0) : Function.Injective (integralAction L C nz) := by
  intro g h he
  change underlying L C g = underlying L C h at he
  apply Subtype.ext
  apply matrix_injective L
  rw [forward L C nz g, forward L C nz h, he]

/-- Transporting an orthonormal Gram matrix back through the period
basis and the rational frame change gives a nonsingular real invariant. -/
theorem invariant (nz : C.det ≠ 0) :
    ∃ B : RealMat, B.IsSymm ∧ B.det ≠ 0 ∧
      ∀ g : motions L C, let A := up (underlying L C g); Aᵀ * B * A = B := by
  have finite : FiniteDimensional ℝ E := Module.Finite.of_basis L
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr
    ((Module.finrank_eq_card_basis L).trans (Fintype.card_fin 3)))
  let T := LinearMap.toMatrix L b.toBasis (LinearMap.id : E →ₗ[ℝ] E)
  let U := LinearMap.toMatrix b.toBasis L (LinearMap.id : E →ₗ[ℝ] E)
  have tu : T * U = 1 := by
    unfold T U
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  let M := AxisOrders.matrices b (motions L C).subtype
  have tr (g : motions L C) : M g * T = T * matrix L g.val := by
    let f := g.val.toLinearEquiv.toLinearMap
    change LinearMap.toMatrix b.toBasis b.toBasis f * T = T * LinearMap.toMatrix L L f
    unfold T
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  let W := T * cast C
  have nzW : W.det ≠ 0 := by
    have wi : W * (cast C⁻¹ * U) = 1 := by
      unfold W
      rw [mul_assoc, ← mul_assoc (cast C), cast_right C nz, one_mul, tu]
    exact left_ne_zero_of_mul (show W.det * (cast C⁻¹ * U).det ≠ 0 by rw [← det_mul, wi, det_one]; exact one_ne_zero)
  refine ⟨Wᵀ * W, by rw [Matrix.IsSymm, transpose_mul, transpose_transpose],
    by rw [det_mul, det_transpose]; exact mul_ne_zero nzW nzW, ?_⟩
  intro g
  have wm : W * up (underlying L C g) = M g * W := by
    unfold W
    rw [mul_assoc, ← intertwine, ← mul_assoc, ← tr, mul_assoc]
  have mo : (M g)ᵀ * M g = 1 := AxisOrders.matrices_orthogonal b (motions L C).subtype g
  change (up (underlying L C g))ᵀ * (Wᵀ * W) * up (underlying L C g) = _
  rw [← mul_assoc, ← transpose_mul, mul_assoc _ W, wm, transpose_mul,
    ← mul_assoc, mul_assoc Wᵀ (M g)ᵀ, mo, mul_one]

theorem representation (nz : C.det ≠ 0) : Nonempty (FiveForm.Representation (motions L C)) := by
  obtain ⟨B, symm, det, orth⟩ := invariant L C nz
  exact FiveForm.of_real (integralAction L C nz) (faithful L C nz) B symm det orth

@[instance_reducible] def action : DistribMulAction (motions L C) Space where
  smul g y := matrix L g.val *ᵥ y
  one_smul y := by
    change matrix L 1 *ᵥ y = y
    rw [map_one, one_mulVec]
  mul_smul g h y := by
    change matrix L (g.val * h.val) *ᵥ y = matrix L g.val *ᵥ (matrix L h.val *ᵥ y)
    rw [map_mul, mulVec_mulVec]
  smul_zero g := Matrix.mulVec_zero _
  smul_add g x y := Matrix.mulVec_add _ _ _

def central : motions L C := ⟨LinearIsometryEquiv.neg ℝ, neg_mem L C⟩

/-- The very same group acts on the physical crystal and carries the
faithful weighted integral representation. -/
def system (nz : C.det ≠ 0) :
    letI := action L C
    Periodic.System (motions L C) E FiveBasis.R := by
  letI := action L C
  let rep := (representation L C nz).some
  refine {
    s := RealData.spatial (motions L C).subtype Subtype.val_injective L ?_
    M := fun g => matrix L (g.val)⁻¹
    mat := fun _ _ => rfl
    rat := fun g => rational L C nz g⁻¹
    det := fun _ => det_abs L _
    z := central L C
    central := ?_
    A := rep.A
    faithful := rep.faithful
    l := rep.l
    c := rep.c
    orth := rep.orth
    residue := FiveForm.residue
    unit := rep.unit
    integral := FiveBasis.R.subtype
    inj := Subtype.val_injective }
  · intro g y
    change L.equivFun.symm (matrix L g.val *ᵥ y) = g.val _
    rw [matrix_apply, LinearEquiv.symm_apply_apply]
  · intro y
    change matrix L (LinearIsometryEquiv.neg ℝ) *ᵥ y = -y
    rw [matrix_apply]
    change L.equivFun (-(L.equivFun.symm y)) = _
    rw [map_neg, LinearEquiv.apply_symm_apply]

theorem system_matrix (nz : C.det ≠ 0) (g : motions L C) :
    letI := action L C
    (system L C nz).M g = matrix L (g.val)⁻¹ := by rfl

variable {B : Type} (a : B → Space)

/-- No prescribed origin is needed. The arithmetic projection is made
after translating the point set to a selected root. -/
def centered (i : B) (j : B) : Space := a j - a i

theorem centered_mem (i : B) (x : Space) :
    x ∈ CommonRead.points (centered a i) ↔ a i + x ∈ CommonRead.points a := by
  constructor
  · rintro ⟨j, r, h⟩
    exact ⟨j, r, by rw [h, centered]; abel⟩
  · rintro ⟨j, r, h⟩
    exact ⟨j, r, by unfold centered; rw [← add_right_inj (a i), h]; abel⟩

theorem centered_fit (i : B) (F : Set Space) (A : RealMat) (x : Space) :
    FifthPoint.Fits (CommonRead.points (centered a i)) F A x ↔
      FifthPoint.Fits (CommonRead.points a) F A (a i + x) := by
  simp only [FifthPoint.Fits, centered_mem, add_assoc]

theorem directions_centered (i : B) (F : Set Space) :
    directions L (centered a i) F = directions L a F := by
  ext g
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (centered_fit a i F _ x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x - a i, (centered_fit a i F _ _).mpr (by rwa [add_sub_cancel])⟩

theorem member (nz : C.det ≠ 0) {g : Iso E} (A : QMat) (M : Integral)
    (eq : (Rat.castHom ℝ).mapMatrix A = matrix L g) (hM : IsUnit M)
    (val : FiveBasis.R.subtype.mapMatrix M = C⁻¹ * A * C) : g ∈ motions L C := by
  refine ⟨hM.unit, ?_⟩
  change matrix L g * cast C = cast C * cast (FiveBasis.R.subtype.mapMatrix M)
  rw [val, map_mul, map_mul, ← mul_assoc, ← mul_assoc, cast_right C nz, one_mul]
  exact congrArg (· * cast C) eq.symm

/-- One template, together with a group that contains every exact
orientation of that template in the original point set. -/
structure Setup (i : B) where
  u : Fin 3 → Space
  t : ℤ
  independent : LinearIndependent ℝ u
  five_sites : (five u t).ncard = 5
  origin : FifthPoint.Fits (CommonRead.points a) (five u t) 1 (a i)
  change : QMat
  nz : change.det ≠ 0
  all : directions L a (five u t) ⊆ motions L change

theorem construct [Fintype B] (i : B) (N : ℤ) :
    ∃ s : Setup L a i, N < s.t := by
  have zero : 0 ∈ CommonRead.points (centered a i) := by
    refine ⟨i, 0, ?_⟩
    funext j
    simp [centered, embed]
  obtain ⟨π, u, t, _, best, independent, ht, five_sites, inside, _, _, all⟩ :=
    FiveBasis.choose_frame L (centered a i) zero N
  let change := FiveBasis.columns π u
  have nz : change.det ≠ 0 := best.nonzero
  refine ⟨⟨u, t, independent, five_sites, ?_, change, nz, ?_⟩, ht⟩
  · intro y hy
    rw [one_mulVec]
    exact (centered_mem a i _).mp (inside hy)
  · intro g hg
    rw [← directions_centered L a i (five u t)] at hg
    obtain ⟨A, M, eq, unit, val⟩ := all g hg
    exact member L change nz A M eq unit val

namespace Setup
variable {L a} {i : B} (s : Setup L a i)

abbrev frame := five s.u s.t
abbrev group := motions L s.change
abbrev Index := ↥(placements L a s.frame)

@[instance_reducible] def enumeration [Fintype B] : Fintype s.Index :=
  (placements_finite L a s.independent (Set.subset_insert _ _)).fintype

theorem views_finite [Fintype B] : (views L a s.frame).Finite :=
  FrameMatrix.views_finite L a s.independent (Set.subset_insert _ _)

theorem contains (g : Iso E) (h : g ∈ directions L a s.frame) :
    g ∈ s.group ∧ g⁻¹ ∈ s.group := ⟨s.all h, s.group.inv_mem (s.all h)⟩

theorem realizes_mem (f : E ≃ᵃⁱ[ℝ] E) (hf : realizes L a s.frame f) :
    f.linearIsometryEquiv ∈ s.group ∧ f.linearIsometryEquiv⁻¹ ∈ s.group :=
  s.contains _ ⟨_, (realizes_iff L a s.frame f).mp hf⟩

def root (j : s.Index) : Space := j.property.choose

theorem root_residue (j : s.Index) : RealData.q (s.root j) = j.val.2 :=
  j.property.choose_spec.1

theorem fit (j : s.Index) :
    FifthPoint.Fits (CommonRead.points a) s.frame (matrix L j.val.1) (s.root j) :=
  j.property.choose_spec.2

theorem root_mem (j : s.Index) : s.root j ∈ CommonRead.points a := by
  have zero : 0 ∈ s.frame := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  simpa using s.fit j 0 zero

/-- The view is indexed by the inverse linear part. Its inverse acts
on a query point by the actual matrix of the embedding. -/
def direction (j : s.Index) : s.group := (⟨j.val.1, s.all ⟨s.root j, s.fit j⟩⟩ : s.group)⁻¹

theorem direction_inv (j : s.Index) : (s.direction j).val⁻¹ = j.val.1 := inv_inv _

theorem identity : ∃ j : s.Index, s.direction j = 1 := by
  have mem : ((1 : Iso E), RealData.q (a i)) ∈ placements L a s.frame :=
    ⟨a i, rfl, by rw [map_one]; exact s.origin⟩
  exact ⟨⟨_, mem⟩, Subtype.ext (inv_one (G := Iso E))⟩

/-- Distinct labels encode precisely the linear part and the period
class of the root. Coincident views do not merge distinct placements. -/
theorem unique (j k : s.Index) :
    j = k ↔ s.direction j = s.direction k ∧ RealData.q (s.root j) = RealData.q (s.root k) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨e, h⟩
    rw [s.root_residue, s.root_residue] at h
    have he := congrArg (fun g : s.group => g.val⁻¹) e
    exact Subtype.ext (Prod.ext ((s.direction_inv j).symm.trans (he.trans (s.direction_inv k))) h)

theorem exhaustive (g : Iso E) (x : Space)
    (h : FifthPoint.Fits (CommonRead.points a) s.frame (matrix L g) x) :
    ∃! j : s.Index, (s.direction j).val⁻¹ = g ∧ RealData.q (s.root j) = RealData.q x := by
  let j : s.Index := ⟨(g, RealData.q x), x, rfl, h⟩
  refine ⟨j, ⟨s.direction_inv j, s.root_residue j⟩, ?_⟩
  rintro k ⟨hg, hx⟩
  exact Subtype.ext (Prod.ext ((s.direction_inv k).symm.trans hg)
    ((s.root_residue k).symm.trans hx))

@[instance_reducible] def coordinateAction : DistribMulAction s.group Space :=
  action L s.change

def periodicSystem :
    letI := s.coordinateAction
    Periodic.System s.group E FiveBasis.R := system L s.change s.nz

theorem residue_eq :
    letI := s.coordinateAction
    s.periodicSystem.residue = FiveForm.residue := rfl

theorem matrix_eq (j : s.Index) :
    letI := s.coordinateAction
    s.periodicSystem.M (s.direction j) = matrix L j.val.1 := by
  let inst := s.coordinateAction
  change matrix L (s.direction j).val⁻¹ = _
  rw [s.direction_inv]

theorem view_eq (j : s.Index) (x : Space) :
    letI := s.coordinateAction
    CommonRead.view a s.direction s.root j x = 1 ↔
      x ∈ seen L a j.val.1 (s.root j) := by
  let inst := s.coordinateAction
  have h : (s.direction j)⁻¹ • x = matrix L j.val.1 *ᵥ x :=
    (s.periodicSystem.mat _ _).trans (congrArg (fun M => M *ᵥ x) (s.matrix_eq j))
  simp [CommonRead.view, seen, h, add_comm]

end Setup

end
end PairLab.FiveSystem
