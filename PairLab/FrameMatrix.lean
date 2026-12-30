module

public import PairLab.RealData
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Affine.Isometry

@[expose] public section

/-!
Fifth-point elimination for all physical isometries, in an arbitrary
period basis. A realization is specified by a root in the periodic set
and a linear isometry on the ambient real inner product space. The
coordinate action need not be orthogonal for the coordinate dot product.
-/
namespace PairLab.FrameMatrix
open Geometry FifthPoint Matrix
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Module.Basis (Fin 3) ℝ E)

abbrev Iso (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E

def matrix : Iso E →* Transform where
  toFun g := LinearMap.toMatrix L L g.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrix_one L
  map_mul' g h := LinearMap.toMatrix_mul L g.toLinearEquiv.toLinearMap h.toLinearEquiv.toLinearMap

theorem matrix_injective : Function.Injective (matrix L) := by
  intro g h e
  have he : g.toLinearEquiv.toLinearMap = h.toLinearEquiv.toLinearMap :=
    (LinearMap.toMatrix L L).injective e
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun he x

theorem matrix_apply (g : Iso E) (y : Space) :
    matrix L g *ᵥ y = L.equivFun (g (L.equivFun.symm y)) := by
  obtain ⟨x, rfl⟩ := L.equivFun.surjective y
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr L L g.toLinearEquiv.toLinearMap x

/-- The bound uses the operator norm of the inverse change of basis.
The normed coordinate space has the sup norm. -/
theorem coordinate_bound (y : Space) :
    ∃ C : ℝ, ∀ A ∈ Set.range (matrix L), ∀ i, |(A *ᵥ y) i| ≤ C := by
  let f := L.equivFunL.toContinuousLinearMap
  refine ⟨‖f‖ * ‖L.equivFun.symm y‖, ?_⟩
  rintro _ ⟨g, rfl⟩ i
  rw [matrix_apply, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f (g (L.equivFun.symm y))) i).trans
    ((f.le_opNorm _).trans_eq (by rw [g.norm_map]))

theorem det_abs (g : Iso E) : |(matrix L g).det| = 1 := by
  let : FiniteDimensional ℝ E := L.finiteDimensional_of_finite
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr
    ((Module.finrank_eq_card_basis L).trans (Fintype.card_fin 3)))
  have h := congrArg Matrix.det (AxisOrders.matrices_orthogonal b (MonoidHom.id (Iso E)) g)
  rw [det_mul, det_transpose, det_one, AxisOrders.matrices_det] at h
  change (LinearMap.det g.toLinearEquiv.toLinearMap) * _ = 1 at h
  change |(LinearMap.toMatrix L L g.toLinearEquiv.toLinearMap).det| = 1
  rw [LinearMap.det_toMatrix]
  rcases sq_eq_one_iff.mp (show (LinearMap.det g.toLinearEquiv.toLinearMap)^2 = 1 from
    (pow_two _).trans h) with h | h <;> simp [h]

abbrev QMat := Matrix (Fin 3) (Fin 3) ℚ

theorem rational_iff (A : Transform) :
    RationalMatrix A ↔ ∃ M : QMat, (Rat.castHom ℝ).mapMatrix M = A := by
  constructor
  · intro h
    choose m hm using fun i j => h i j
    exact ⟨Matrix.of m, Matrix.ext fun i j => hm i j⟩
  · rintro ⟨M, rfl⟩ i j
    exact ⟨M i j, rfl⟩

theorem rational_inv {g : Iso E} (h : RationalMatrix (matrix L g)) :
    RationalMatrix (matrix L g⁻¹) := by
  obtain ⟨M, hM⟩ := (rational_iff _).mp h
  have hdet : M.det ≠ 0 := by
    intro hd
    have he := det_abs L g
    rw [← hM, ← RingHom.map_det, hd, map_zero, abs_zero] at he
    exact zero_ne_one he
  apply (rational_iff _).mpr
  refine ⟨M⁻¹, ?_⟩
  calc
    _ = (Rat.castHom ℝ).mapMatrix M⁻¹ * (matrix L g * matrix L g⁻¹) := by
      rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← hM, ← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        map_one, one_mul]

/-- All ambient linear isometries rational in period coordinates. -/
def rationalGroup : Subgroup (Iso E) where
  carrier := {g | RationalMatrix (matrix L g)}
  one_mem' := (rational_iff _).mpr ⟨1, by rw [map_one, map_one]⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨M, hM⟩ := (rational_iff _).mp hg
    obtain ⟨N, hN⟩ := (rational_iff _).mp hh
    exact (rational_iff _).mpr ⟨M * N, by rw [map_mul, map_mul, hM, hN]⟩
  inv_mem' := fun h => rational_inv L h

def four (u : Fin 3 → Space) : Set Space := insert 0 (Set.range u)
def five (u : Fin 3 → Space) (t : ℤ) : Set Space := insert (embed (curve t)) (four u)

theorem determines {u : Fin 3 → Space} (hu : LinearIndependent ℝ u)
    (A B : Transform) (h : ∀ v ∈ four u, A *ᵥ v = B *ᵥ v) : A = B := by
  let b := basisOfLinearIndependentOfCardEqFinrank hu
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  apply Matrix.mulVecLin_injective
  apply b.ext
  intro i
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.mulVecLin_apply]
  exact h (u i) (Set.mem_insert_of_mem _ (Set.mem_range_self _))

theorem four_finite (u : Fin 3 → Space) : (four u).Finite :=
  (Set.finite_range u).insert _

theorem five_card {u : Fin 3 → Space} (hu : LinearIndependent ℝ u) {t : ℤ}
    (ht : embed (curve t) ∉ four u) : (five u t).ncard = 5 := by
  have h0 : (0 : Space) ∉ Set.range u := fun ⟨i, h⟩ => hu.ne_zero i h
  rw [five, Set.ncard_insert_of_notMem ht (four_finite u), four,
    Set.ncard_insert_of_notMem h0 (Set.finite_range u), Set.ncard_range_of_injective hu.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

variable {B : Type} [Fintype B] (a : B → Space) {u : Fin 3 → Space}

omit [Fintype B] in
private theorem cover (x : Space) (hx : x ∈ CommonRead.points a) :
    ∃ r ∈ Set.range a, ∃ t : Lattice, x = r + embed t := by
  obtain ⟨b, t, ht⟩ := hx
  exact ⟨a b, Set.mem_range_self _, t, ht⟩

/-- The coordinates of all signed rigid motions of the physical space. -/
def directions (F : Set Space) : Set (Iso E) :=
  {g | ∃ x, Fits (CommonRead.points a) F (matrix L g) x}

theorem directions_finite (hu : LinearIndependent ℝ u) {F : Set Space} (hF : four u ⊆ F) :
    (directions L a F).Finite := by
  have h := FifthPoint.finite_orientations (Set.finite_range a) (cover a)
    (four_finite u) (Set.mem_insert _ _) (determines hu) (fun v _ => coordinate_bound L v)
  apply (h.preimage (matrix_injective L).injOn).subset
  rintro g ⟨x, hx⟩
  exact ⟨Set.mem_range_self _, x, fun v hv => hx v (hF hv)⟩

/-- A linear part together with the root modulo the integer period lattice.
The periods here need not be primitive. -/
def placements (F : Set Space) : Set (Iso E × Compression.Torus) :=
  {p | ∃ x, RealData.q x = p.2 ∧ Fits (CommonRead.points a) F (matrix L p.1) x}

theorem placements_finite (hu : LinearIndependent ℝ u) {F : Set Space} (hF : four u ⊆ F) :
    (placements L a F).Finite := by
  apply ((directions_finite L a hu hF).image2 Prod.mk
    (Set.finite_range (RealData.b a))).subset
  rintro ⟨g, t⟩ ⟨x, ht, hx⟩
  have hx₀ : x ∈ CommonRead.points a := by simpa using hx 0 (hF (Set.mem_insert _ _))
  obtain ⟨i, hi⟩ := (RealData.point_iff a x).mp hx₀
  exact ⟨g, ⟨x, hx⟩, t, ⟨i, hi.symm.trans ht⟩, rfl⟩

/-- Pulling a point set back to the frame, with no truncation of the view. -/
def seen (g : Iso E) (x : Space) : Set Space :=
  {v | x + matrix L g *ᵥ v ∈ CommonRead.points a}

def views (F : Set Space) : Set (Set Space) :=
  {Y | ∃ (g : Iso E) (x : Space), Fits (CommonRead.points a) F (matrix L g) x ∧
    Y = seen L a g x}

omit [Fintype B] in
theorem seen_periodic (g : Iso E) (x : Space) (r : Lattice) :
    seen L a g (x + embed r) = seen L a g x := by
  ext v
  unfold seen
  simp only [Set.mem_ofPred_eq, add_right_comm x (embed r), CommonRead.periodic]

theorem views_finite (hu : LinearIndependent ℝ u) {F : Set Space} (hF : four u ⊆ F) :
    (views L a F).Finite := by
  apply ((directions_finite L a hu hF).image2 (seen L a) (Set.finite_range a)).subset
  rintro Y ⟨g, x, h, rfl⟩
  have hx : x ∈ CommonRead.points a := by simpa using h 0 (hF (Set.mem_insert _ _))
  obtain ⟨b, r, hr⟩ := hx
  exact ⟨g, ⟨x, h⟩, a b, Set.mem_range_self _, by rw [hr, seen_periodic]⟩

/-- Given the original three independent physical columns in period
coordinates, choose the fifth point without a prior list of motions.
Every exact copy, including a reflected one, has rational linear part
and rational inverse. -/
theorem choose_frame (hu : LinearIndependent ℝ u) (h₀ : 0 ∈ CommonRead.points a)
    (inside : ∀ i, u i ∈ CommonRead.points a) (N : ℤ) :
    ∃ t : ℤ, N < t ∧ (five u t).ncard = 5 ∧ five u t ⊆ CommonRead.points a ∧
      (placements L a (five u t)).Finite ∧ (views L a (five u t)).Finite ∧
      ∀ g ∈ directions L a (five u t), g ∈ rationalGroup L ∧ g⁻¹ ∈ rationalGroup L := by
  have periods (r : Lattice) : embed r ∈ CommonRead.points a := by
    simpa using (CommonRead.periodic a 0 r).mpr h₀
  have hf : four u ⊆ CommonRead.points a := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact h₀
    · exact inside i
  obtain ⟨t, ht, fresh, hX, rat⟩ := FifthPoint.fifth_point (Set.finite_range a) (cover a)
    periods (four_finite u) (Set.mem_insert _ _) hf (determines hu)
    (fun v _ => coordinate_bound L v) N
  have sub : four u ⊆ five u t := Set.subset_insert _ _
  refine ⟨t, ht, five_card hu fresh, hX, placements_finite L a hu sub,
    views_finite L a hu sub, ?_⟩
  rintro g ⟨x, hx⟩
  have hg : g ∈ rationalGroup L := rat _ (Set.mem_range_self g) x hx
  exact ⟨hg, (rationalGroup L).inv_mem hg⟩

/-! ## Ambient affine isometries and quotienting by period translations -/

def physical : Set E := {x | L.equivFun x ∈ CommonRead.points a}

def realizes (F : Set Space) (f : E ≃ᵃⁱ[ℝ] E) : Prop :=
  ∀ v ∈ F, f (L.equivFun.symm v) ∈ physical L a

def descriptor (f : E ≃ᵃⁱ[ℝ] E) : Iso E × Compression.Torus :=
  (f.linearIsometryEquiv, RealData.q (L.equivFun (f 0)))

private theorem affine_apply (f : E ≃ᵃⁱ[ℝ] E) (x : E) :
    f x = f.linearIsometryEquiv x + f 0 := by
  simpa only [vadd_eq_add, add_zero] using f.map_vadd (0 : E) x

theorem same_descriptor (f g : E ≃ᵃⁱ[ℝ] E) :
    descriptor L f = descriptor L g ↔
      ∃ r : Lattice, ∀ x : E, f x = g x + L.equivFun.symm (embed r) := by
  rw [descriptor, descriptor, Prod.mk.injEq, RealData.q_eq]
  constructor
  · rintro ⟨he, r, hr⟩
    have h0 : f 0 = g 0 + L.equivFun.symm (embed r) := by
      apply L.equivFun.injective
      rw [hr, map_add, LinearEquiv.apply_symm_apply]
    exact ⟨r, fun x => by rw [affine_apply f x, affine_apply g x, he, h0, add_assoc]⟩
  · rintro ⟨r, hr⟩
    refine ⟨?_, r, by rw [hr 0, map_add, LinearEquiv.apply_symm_apply]⟩
    apply LinearIsometryEquiv.ext
    intro x
    have h : f.linearIsometryEquiv x + f 0 =
        g.linearIsometryEquiv x + g 0 + L.equivFun.symm (embed r) := by
      rw [← affine_apply, ← affine_apply, hr]
    rw [hr 0, add_assoc] at h
    exact add_right_cancel h

omit [Fintype B] in
theorem realizes_iff (F : Set Space) (f : E ≃ᵃⁱ[ℝ] E) :
    realizes L a F f ↔
      Fits (CommonRead.points a) F (matrix L f.linearIsometryEquiv) (L.equivFun (f 0)) := by
  have he (v : Space) :
      L.equivFun (f (L.equivFun.symm v)) =
        L.equivFun (f 0) + matrix L f.linearIsometryEquiv *ᵥ v := by
    rw [affine_apply f (L.equivFun.symm v), map_add, add_comm, matrix_apply]
  simp only [realizes, physical, Set.mem_ofPred_eq, he, Fits]

/-- Start directly with three independent physical position vectors.
The finite descriptor set is exactly a set of embeddings modulo periods
by same_descriptor. Reflections are included throughout. -/
theorem physical_frame (v : Fin 3 → E) (hv : LinearIndependent ℝ v)
    (h₀ : 0 ∈ physical L a) (inside : ∀ i, v i ∈ physical L a) (N : ℤ) :
    let u := L.equivFun ∘ v
    ∃ t : ℤ, N < t ∧ (five u t).ncard = 5 ∧ five u t ⊆ CommonRead.points a ∧
      (descriptor L '' {f | realizes L a (five u t) f}).Finite ∧
      (views L a (five u t)).Finite ∧
      ∀ f : E ≃ᵃⁱ[ℝ] E, realizes L a (five u t) f →
        f.linearIsometryEquiv ∈ rationalGroup L ∧
        f.linearIsometryEquiv⁻¹ ∈ rationalGroup L := by
  let u := L.equivFun ∘ v
  have hu : LinearIndependent ℝ u := hv.map' L.equivFun.toLinearMap L.equivFun.ker
  have h0 : (0 : Space) ∈ CommonRead.points a := by
    change L.equivFun 0 ∈ CommonRead.points a at h₀
    rwa [map_zero] at h₀
  obtain ⟨t, ht, card, hX, finite, hviews, rational⟩ := choose_frame L a hu h0 inside N
  refine ⟨t, ht, card, hX, finite.subset ?_, hviews, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨L.equivFun (f 0), rfl, (realizes_iff L a _ f).mp hf⟩
  · intro f hf
    exact rational _ ⟨_, (realizes_iff L a _ f).mp hf⟩

/-! ## Reading a finite table directly in physical space -/

@[instance_reducible] def action : DistribMulAction (rationalGroup L) Space where
  smul g y := matrix L g.val *ᵥ y
  one_smul y := by
    change matrix L 1 *ᵥ y = y
    rw [map_one, one_mulVec]
  mul_smul g h y := by
    change matrix L (g.val * h.val) *ᵥ y = matrix L g.val *ᵥ (matrix L h.val *ᵥ y)
    rw [map_mul, mulVec_mulVec]
  smul_zero g := Matrix.mulVec_zero _
  smul_add g x y := Matrix.mulVec_add _ _ _

def spatial :
    letI := action L
    LocalModel.Spatial (rationalGroup L) RealData.q E := by
  letI := action L
  apply RealData.spatial (rationalGroup L).subtype Subtype.val_injective L
  intro g y
  change L.equivFun.symm (matrix L g.val *ᵥ y) = g.val _
  rw [matrix_apply, LinearEquiv.symm_apply_apply]

/-- Even the common-cell enumeration can use the original real-space
membership queries. The group element attached to a view is the inverse
of the embedding's linear part. -/
theorem physical_readings {I : Type} [Fintype I] (f : I → E ≃ᵃⁱ[ℝ] E)
    (sep : ∀ b c r, a b - a c = embed r → b = c)
    (rat : ∀ i, (f i).linearIsometryEquiv ∈ rationalGroup L) :
    letI := action L
    let p (i : I) : rationalGroup L := (⟨(f i).linearIsometryEquiv, rat i⟩ : rationalGroup L)⁻¹
    ∃ (n : ℕ) (_ : 0 < n) (C : Readings.CommonCell (CommonRead.offsets a) p
      (fun i y => if f i (L.equivFun.symm y) ∈ physical L a then 1 else 0)), C.k = n ^ 3 := by
  let := action L
  let p (i : I) : rationalGroup L := (⟨(f i).linearIsometryEquiv, rat i⟩ : rationalGroup L)⁻¹
  let x (i : I) := L.equivFun (f i 0)
  let A (i : I) := matrix L (f i).linearIsometryEquiv
  have mat (i : I) (y : Space) : (p i)⁻¹ • y = A i *ᵥ y := by
    unfold p
    rw [inv_inv]
    rfl
  have he : CommonRead.view a p x = fun i y =>
      if f i (L.equivFun.symm y) ∈ physical L a then 1 else 0 := by
    funext i y
    unfold CommonRead.view
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    rw [mat]
    change (A i *ᵥ y + x i ∈ CommonRead.points a) =
      (L.equivFun (f i (L.equivFun.symm y)) ∈ CommonRead.points a)
    unfold A
    rw [affine_apply (f i) (L.equivFun.symm y), map_add, matrix_apply]
  have result := CommonRead.common a p x sep A mat (fun i => rat i) (fun i => det_abs L _)
  rw [he] at result
  exact result

end
end PairLab.FrameMatrix
