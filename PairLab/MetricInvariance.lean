module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Distance invariance of kernels on labelled configurations. Successively
aligning the vectors by reflections avoids all spanning and independence
conditions, including any assumption on the dimension of the ambient space.
-/
namespace PairLab.MetricInvariance
open Submodule
open scoped Classical InnerProductSpace
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Match one additional vector by a reflection that fixes the vectors
already matched. If the new vectors agree, this reflection is the identity. -/
theorem match_gram (x y : ι → E) (h : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ)
    (S : Finset ι) : ∃ g : E ≃ₗᵢ[ℝ] E, ∀ i ∈ S, g (x i) = y i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g, hg⟩ := ih
    have hn : ‖g (x i)‖ = ‖y i‖ := by
      rw [g.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
    let r := (ℝ ∙ (g (x i) - y i))ᗮ.reflection
    refine ⟨g.trans r, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Submodule.reflection_sub hn
    · change r (g (x j)) = y j
      refine Eq.trans (reflection_mem_subspace_eq_self ?_) (hg j hj)
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, g.inner_map_map,
        h, hg j hj, sub_self]

/-- The entire configurations agree under a single linear isometry
followed by a translation. A basepoint is chosen only for nonempty data. -/
theorem rigid [Fintype ι] (x y : ι → E)
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ (g : E ≃ₗᵢ[ℝ] E) (t : E), (fun i => g (x i) + t) = y := by
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · exact ⟨LinearIsometryEquiv.refl ℝ E, 0, funext fun i => isEmptyElim i⟩
  obtain ⟨o⟩ := nonempty
  let u (i : ι) := x i - x o
  let v (i : ι) := y i - y o
  have hn (i : ι) : ‖u i‖ = ‖v i‖ := by
    simpa only [dist_eq_norm] using h i o
  have gram (i j : ι) : ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ := by
    have he : ‖u i - u j‖ ^ 2 = ‖v i - v j‖ ^ 2 := by
      simp only [u, v, sub_sub_sub_cancel_right, ← dist_eq_norm, h]
    rw [norm_sub_sq_real (u i) (u j), norm_sub_sq_real (v i) (v j), hn i, hn j] at he
    linarith
  obtain ⟨g, hg⟩ := match_gram u v gram Finset.univ
  refine ⟨g, y o - g (x o), ?_⟩
  funext i
  calc
    g (x i) + (y o - g (x o)) = g (u i) + y o := by unfold u; rw [map_sub]; abel
    _ = y i := by rw [hg i (Finset.mem_univ _)]; exact sub_add_cancel _ _

theorem distances {n : ℕ} (K : (Fin n → E) → ℝ)
    (invariant : ∀ (g : E ≃ₗᵢ[ℝ] E) t x, K (fun i => g (x i) + t) = K x) :
    ∀ x y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → K x = K y := by
  intro x y h
  obtain ⟨g, t, eq⟩ := rigid x y h
  exact (invariant g t x).symm.trans (congrArg K eq)

theorem squared_distances {n : ℕ} (K : (Fin n → E) → ℝ)
    (invariant : ∀ (g : E ≃ₗᵢ[ℝ] E) t x, K (fun i => g (x i) + t) = K x) :
    ∀ x y, (∀ i j, ‖x i - x j‖ ^ 2 = ‖y i - y j‖ ^ 2) → K x = K y := by
  intro x y h
  apply distances K invariant
  intro i j
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h i j)

end
end PairLab.MetricInvariance
