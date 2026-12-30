module

public import PairLab.PoleGeometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
Crystallographic point groups, including reflections. A lattice need
not have an orthogonal basis. Its coordinate functionals give a finite
box for every bounded set of lattice points. An action is determined
by the images of the three basis vectors.
-/

namespace PairLab.LatticePoint
open AxisOrders
open scoped Classical
noncomputable section

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem finite_ball (L : Module.Basis (Fin 3) ℝ E) (R : ℝ) :
    {x : E | x ∈ lattice L ∧ ‖x‖ ≤ R}.Finite := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis L
  let coord (i : Fin 3) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (L.coord i)
  choose N hN using fun i => exists_int_gt (‖coord i‖ * R)
  have box : {z : Fin 3 → ℤ | ∀ i, z i ∈ Set.Icc (-(N i)) (N i)}.Finite :=
    Set.Finite.pi' (t := fun i => Set.Icc (-(N i)) (N i)) (fun _ => Set.finite_Icc _ _)
  let point (z : Fin 3 → ℤ) := L.equivFun.symm (fun i => (z i : ℝ))
  apply (box.image point).subset
  rintro x ⟨hx, hr⟩
  choose z hz using lattice_coordinate L hx
  refine ⟨z, ?_, ?_⟩
  · intro i
    have hi := ((coord i).le_opNorm_of_le hr).trans (hN i).le
    rw [show coord i x = (z i : ℝ) from hz i, Real.norm_eq_abs] at hi
    exact_mod_cast abs_le.mp hi
  · apply L.equivFun.injective
    unfold point
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun i => (hz i).symm

/-- This direction uses neither a prior cardinality bound nor a finite
enumeration of the point group. Each column has finitely many choices. -/
theorem finite_of_lattice (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E) (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) :
    Finite G := by
  let column (i : Fin 3) := {x : E | x ∈ lattice L ∧ ‖x‖ ≤ ‖L i‖}
  have fin (i : Fin 3) : Finite (column i) := (finite_ball L ‖L i‖).to_subtype
  let images : G → ∀ i, column i := fun g i =>
    ⟨ρ g (L i), pres g _ (Submodule.subset_span (Set.mem_range_self i)), (ρ g).norm_map _ |>.le⟩
  apply Finite.of_injective images
  intro g h eq
  apply faith
  have same : (ρ g).toLinearEquiv.toLinearMap = (ρ h).toLinearEquiv.toLinearMap := by
    apply L.ext
    intro i
    exact congrArg Subtype.val (congrFun eq i)
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun same x

theorem structure_of_lattice [Fintype G]
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E) (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) :
    Fintype.card G ≤ 48 ∧ ∃ N : Subgroup G, N.Normal ∧ N.index ≤ 6 ∧
      Nat.card N ≤ 8 ∧ Characters.Elementary N := by
  obtain ⟨R, grp, fin, A, pr, sign, inj, orth, det, tr, pair, sq⟩ :=
    point_group_input ρ faith L pres
  exact PoleGeometry.point_group A inj orth det tr pr sign pair sq

/-- Version with no finiteness assumption. -/
theorem classification (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E) (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) :
    Finite G ∧ Nat.card G ≤ 48 ∧ ∃ N : Subgroup G, N.Normal ∧ N.index ≤ 6 ∧
      Nat.card N ≤ 8 ∧ Characters.Elementary N := by
  have fin := finite_of_lattice ρ faith L pres
  let : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact ⟨fin, structure_of_lattice ρ faith L pres⟩

end
end PairLab.LatticePoint
