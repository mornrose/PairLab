module

public import PairLab.LatticePoint
public import PairLab.PairStabilizer

@[expose] public section

/-!
Geometric inputs for the orientation filter. The acting group may be
infinite and the lattice basis need not be orthogonal. Each bounded
piece of a displacement coset is finite. An isometry fixing the first
two lattice vectors is determined by its determinant.
-/

namespace PairLab.SpatialBounds
open AxisOrders Orientation PairStabilizer
open scoped InnerProductSpace Classical
noncomputable section

variable {X Y B G E : Type} [AddCommGroup X] [AddCommGroup Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A representative is chosen only if the fiber in question is nonempty. -/
theorem coset_ball (e : X ≃+ E) (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) (y : Y) (R : ℝ) :
    {x : X | q x = y ∧ ‖e x‖ ≤ R}.Finite := by
  by_cases hit : ∃ z, q z = y
  · obtain ⟨z, rfl⟩ := hit
    apply ((LatticePoint.finite_ball L (R + ‖e z‖)).image
      (fun v => e.symm v + z)).subset
    rintro x ⟨hx, hr⟩
    refine ⟨e (x-z), ⟨(ker _).mp ?_, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hx, sub_self]
    · rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add_left hr _)
    · simp only [AddEquiv.symm_apply_apply, sub_add_cancel]
  · exact Set.finite_empty.subset fun x hx => (hit ⟨x, hx.1⟩).elim

theorem bounded_displacements [Fintype B] (e : X ≃+ E) (q : X →+ Y)
    (L : Module.Basis (Fin 3) ℝ E) (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L)
    (b : B → Y) (R : ℝ) :
    {x : X | q x ∈ differences b ∧ ‖e x‖ ≤ R}.Finite := by
  apply (Set.finite_iUnion fun t : differences b => coset_ball e q L ker t.val R).subset
  rintro x ⟨hx, hr⟩
  exact Set.mem_iUnion.mpr ⟨⟨q x, hx⟩, rfl, hr⟩

variable [Group G]
section
variable [MulAction G X]

theorem shell_finite [Fintype B] (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (equiv : ∀ g x, e (g • x) = ρ g (e x)) (q : X →+ Y)
    (L : Module.Basis (Fin 3) ℝ E) (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L)
    (b : B → Y) (a : X) : (shell G (displacements q b) a).Finite := by
  apply (bounded_displacements e q L ker b ‖e a‖).subset
  rintro x ⟨⟨g, rfl⟩, i, h⟩
  refine ⟨(mem_differences _).mpr ?_, by rw [equiv, LinearIsometryEquiv.norm_map]⟩
  rcases h with ⟨j, h⟩ | ⟨j, h⟩
  · exact ⟨i, j, h⟩
  · refine ⟨j, i, ?_⟩
    rw [← h, map_neg, add_assoc, neg_add_cancel, add_zero]

theorem period_hit (e : X ≃+ E) (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) (b : B → Y) (i : B) (j : Fin 3) :
    e.symm (L j) ∈ displacements q b i := by
  have ht : e.symm (L j) ∈ q.ker :=
    (ker _).mpr (by rw [AddEquiv.apply_symm_apply]; exact Submodule.subset_span (Set.mem_range_self _))
  exact ⟨i, by rw [AddMonoidHom.mem_ker.mp ht, add_zero]⟩

theorem hit [Nonempty B] (e : X ≃+ E) (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) (b : B → Y) :
    ∃ i, e.symm (L 0) ∈ displacements q b i ∧ e.symm (L 1) ∈ displacements q b i := by
  obtain ⟨i⟩ := ‹Nonempty B›
  exact ⟨i, period_hit e q L ker b i 0, period_hit e q L ker b i 1⟩

/-! ## The joint stabilizer of two independent directions -/

def orientation (A : E ≃ₗᵢ[ℝ] E) := LinearMap.det A.toLinearEquiv.toLinearMap

private theorem third (L : Module.Basis (Fin 3) ℝ E) (A : E ≃ₗᵢ[ℝ] E)
    (ha : A (L 0) = L 0) (hb : A (L 1) = L 1) :
    orientation A = L.repr (A (L 2)) 2 := by
  rw [orientation, ← LinearMap.det_toMatrix L, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, ha, hb]

/-- The difference of the two possible last columns has zero third
coordinate in L and is perpendicular to the first two basis vectors. -/
theorem determined (L : Module.Basis (Fin 3) ℝ E) (A C : E ≃ₗᵢ[ℝ] E)
    (ha : A (L 0) = L 0) (hb : A (L 1) = L 1)
    (hc : C (L 0) = L 0) (hd : C (L 1) = L 1)
    (same : orientation A = orientation C) : A = C := by
  let v := A (L 2) - C (L 2)
  have coord : L.repr v 2 = 0 := by
    rw [third L A ha hb, third L C hc hd] at same
    simp only [v, map_sub, sub_apply, same, sub_self]
  have perp (i : Fin 3) (h : A (L i) = L i) (h' : C (L i) = L i) :
      ⟪L i, v⟫_ℝ = 0 := by
    have ea := A.inner_map_map (L i) (L 2)
    have ec := C.inner_map_map (L i) (L 2)
    rw [h] at ea
    rw [h'] at ec
    unfold v
    rw [inner_sub_right, ea, ec, sub_self]
  have zero : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    conv_lhs => lhs; rw [← L.sum_repr v]
    rw [sum_inner, Fin.sum_univ_three]
    simp only [real_inner_smul_left, perp 0 ha hc, perp 1 hb hd, coord,
      mul_zero, zero_mul, add_zero]
  have same_map : A.toLinearEquiv.toLinearMap = C.toLinearEquiv.toLinearMap := by
    apply L.ext
    intro i
    fin_cases i
    · exact ha.trans hc.symm
    · exact hb.trans hd.symm
    · exact sub_eq_zero.mp zero
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun same_map x

theorem stabilizer_inj (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (equiv : ∀ g x, e (g • x) = ρ g (e x)) (L : Module.Basis (Fin 3) ℝ E) :
    Set.InjOn (fun g => orientation (ρ g)) (stabilizer G (e.symm (L 0)) (e.symm (L 1))) := by
  have fix (g : G) (t : E) (h : g • e.symm t = e.symm t) : ρ g t = t := by
    simpa only [equiv, AddEquiv.apply_symm_apply] using congrArg e h
  intro g hg k hk h
  exact faith (determined L _ _ (fix g _ hg.1) (fix g _ hg.2)
    (fix k _ hk.1) (fix k _ hk.2) h)

private theorem sign (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (L : Module.Basis (Fin 3) ℝ E) (g : G) :
    orientation (ρ g) ∈ ({1,-1} : Set ℝ) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis L
  have dim : Module.finrank ℝ E = 3 := by rw [Module.finrank_eq_card_basis L, Fintype.card_fin]
  let basis := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  have h := det_sign _ (matrices_orthogonal basis ρ g)
  rw [matrices_det] at h
  exact h

theorem stabilizer_finite (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (equiv : ∀ g x, e (g • x) = ρ g (e x)) (L : Module.Basis (Fin 3) ℝ E) :
    (stabilizer G (e.symm (L 0)) (e.symm (L 1))).Finite := by
  apply Set.Finite.of_finite_image _ (stabilizer_inj e ρ faith equiv L)
  apply (show ({1, -1} : Set ℝ).Finite from (Set.finite_singleton _).insert _).subset
  rintro _ ⟨g, _, rfl⟩
  exact sign ρ L g

theorem stabilizer_le_two (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (equiv : ∀ g x, e (g • x) = ρ g (e x)) (L : Module.Basis (Fin 3) ℝ E) :
    (stabilizer G (e.symm (L 0)) (e.symm (L 1))).ncard ≤ 2 := by
  have le := Set.ncard_le_ncard_of_injOn (fun g => orientation (ρ g))
    (fun g _ => sign ρ L g) (stabilizer_inj e ρ faith equiv L)
  rwa [Set.ncard_pair (by norm_num : (1 : ℝ) ≠ -1)] at le

theorem inputs [Fintype B] [Nonempty B] (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (faith : Function.Injective ρ) (equiv : ∀ g x, e (g • x) = ρ g (e x))
    (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) (b : B → Y) :
    (∃ i, e.symm (L 0) ∈ displacements q b i ∧ e.symm (L 1) ∈ displacements q b i) ∧
    (∀ a, (shell G (displacements q b) a).Finite) ∧
    (stabilizer G (e.symm (L 0)) (e.symm (L 1))).Finite :=
  ⟨hit e q L ker b, shell_finite e ρ equiv q L ker b, stabilizer_finite e ρ faith equiv L⟩

end

variable [DistribMulAction G X] [Fintype B]

/-- Finiteness of the pair-count stabilizer needs no completeness
assumption on the period quotient. -/
theorem finite_sym [Nonempty B] (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (faith : Function.Injective ρ) (equiv : ∀ g x, e (g • x) = ρ g (e x))
    (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) (b : B → Y) :
    Finite (Sym G (displacements q b)) := by
  obtain ⟨hh, hs, hj⟩ := inputs e ρ faith equiv q L ker b
  exact Centre.finite_sym hh hs hj

/-- Completeness of the period quotient makes each pair symmetry
preserve the lattice, giving the stronger crystallographic bounds. -/
theorem symmetry_structure (e : X ≃+ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (faith : Function.Injective ρ) (equiv : ∀ g x, e (g • x) = ρ g (e x))
    (q : X →+ Y) (L : Module.Basis (Fin 3) ℝ E)
    (ker : ∀ x, x ∈ q.ker ↔ e x ∈ lattice L) {b : B → Y} (full : Full b) :
    Finite (J G q b) ∧ Nat.card (J G q b) ≤ 48 ∧
      ∃ N : Subgroup (J G q b), N.Normal ∧ N.index ≤ 6 ∧ Nat.card N ≤ 8 ∧
        Characters.Elementary N := by
  refine LatticePoint.classification (ρ.comp (J G q b).subtype)
    (faith.comp Subtype.val_injective) L ?_
  intro g v hv
  have hk := (ker (e.symm v)).mpr (by rw [AddEquiv.apply_symm_apply]; exact hv)
  have hm := (ker _).mp ((ker_iff full g _).mpr hk)
  rw [equiv, AddEquiv.apply_symm_apply] at hm
  exact hm

end
end PairLab.SpatialBounds
