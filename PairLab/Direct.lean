module

public import PairLab.One

@[expose] public section

/-! Fully expanded upper bound. Its proposition only uses ordinary
Lean and Mathlib objects. The project-specific definitions first
appear in the proof. -/
namespace PairLab.Direct
open scoped Classical ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem single_phase_105 (X : Set E) (occupied : X.Nonempty)
    (finite : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite)
    (L : Module.Basis (Fin 3) ℝ E)
    (periods : ∀ r : Fin 3 → ℤ, ∀ y,
      y ∈ X ↔ y + L.equivFun.symm (fun j => (r j : ℝ)) ∈ X) :
    ∃ (K : ∀ n : ℕ, (Fin n → E) → ℝ) (R M : ℝ),
      0 ≤ R ∧ 0 ≤ M ∧
      (∀ n, ContDiff ℝ ∞ (K n)) ∧
      (∀ n x, |K n x| ≤ M) ∧
      (∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x) ∧
      (∀ n x y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → K n x = K n y) ∧
      (∀ n x (i j : Fin n), R < dist (x i) (x j) → K n x = 0) ∧
      (∀ n, ¬ (2 ≤ n ∧ n ≤ 105) → ∀ x, K n x = 0) ∧
      (∀ (J : Type) [Fintype J] (x : J → E), -(Fintype.card J : ℝ) ≤
        ∑ T ∈ (Finset.univ : Finset J).powerset,
          K T.card (fun j => x (T.equivFin.symm j).val)) ∧
      (∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (a : I → E) (P : (Fin 3 → ℤ) →+ E),
        (∀ r : ℝ, {u | ‖P u‖ ≤ r}.Finite) ∧
        Function.Injective (fun z : I × (Fin 3 → ℤ) => a z.1 + P z.2) ∧
        Set.range (fun z : I × (Fin 3 → ℤ) => a z.1 + P z.2) = X) ∧
      ∀ (I Λ : Type) [Fintype I] [Nonempty I] [AddCommGroup Λ] (a : I → E) (P : Λ →+ E),
        (∀ r : ℝ, {u | ‖P u‖ ≤ r}.Finite) →
        let y := fun z : I × Λ => a z.1 + P z.2
        Function.Injective y →
        let cost := fun T : Finset (I × Λ) => K T.card (fun j => y (T.equivFin.symm j).val)
        let once := fun A : Finset (Finset (I × Λ)) =>
          (∀ T ∈ A, cost T ≠ 0) ∧
          (∀ S, cost S ≠ 0 → ∃! T, T ∈ A ∧ ∃ t : Λ, S.image (fun z => (z.1,z.2+t)) = T)
        (∃ A, once A) ∧
        ∃ e : ℝ, (∀ A, once A → (∑ T ∈ A, cost T) / (Fintype.card I : ℝ) = e) ∧
          -1 ≤ e ∧ (e = -1 ↔ ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ v,
            x + O v ∈ Set.range y ↔ v ∈ X) := by

  have cryst : UpperBound.Crystal X := ⟨occupied,finite,L,periods⟩
  obtain ⟨K,R,M,g,metric,stable,_,_,sel⟩ := UpperBound.single_phase_105 X cryst
  refine ⟨K,R,M,g.range_nonneg,g.bound_nonneg,g.smooth,g.bound,g.symmetric,metric,
    ?_,g.order,?_,?_,?_⟩
  · intro n x i j far
    apply g.range n x i j _ far
    rintro rfl
    rw [dist_self] at far
    exact not_lt.mpr g.range_nonneg far
  · intro J _ x
    refine (stable J x).trans_eq (Finset.sum_subset (Finset.filter_subset _ _) ?_)
    intro T ht miss
    exact g.order T.card (fun ha => miss (Finset.mem_filter.mpr ⟨ht,ha⟩)) _
  · obtain ⟨I,fi,ne,C,eq⟩ := UpperBound.present X cryst
    exact ⟨I,fi,ne,C.site,C.shift,C.finite,C.distinct,eq⟩
  intro I Λ _ _ _ a P fin y distinct cost once
  let C : Packing.Cell I Λ E := ⟨a,P,fin,distinct⟩
  obtain ⟨e,energy,lo,crit⟩ := sel I Λ C
  have rep (A) : once A ↔ One.Representatives K C A := by
    change _ ↔ (∀ T ∈ A, cost T ≠ 0) ∧
      (∀ S, cost S ≠ 0 → ∃! T, T ∈ A ∧ Periodize.Related S T)
    unfold once Periodize.Related
    simp only [← OrbitLaw.translate_eq]
    rfl
  have h := (One.energy_iff K C g e).mpr energy
  obtain ⟨A,ha⟩ := h.1
  exact ⟨⟨A,(rep A).mpr ha⟩,e,fun B hb => h.2 B ((rep B).mp hb),lo,crit⟩

end
end PairLab.Direct
