module

public import PairLab.MatchPair

@[expose] public section

namespace PairLab.MatchPair
open EuclideanPair Geometry Cluster Packing Periodize
open scoped Classical
noncomputable section

variable {I Λ : Type} [AddCommGroup Λ] (C : Cell I Λ E)
    (K : KernelLaw.Kernels E) {R M : ℝ} (reg : KernelLaw.Regular K R M)

include reg in
theorem same {n : ℕ} (T : Support I Λ) (card : T.card = n)
    (y : Positions n) (h : Links C T y) :
    KernelLaw.value K C.y T = lift K n (embed ∘ y) := by
  subst n
  obtain ⟨t,e,he⟩ := h
  let σ := e.trans T.equivFin
  let x := fun j => C.y (T.equivFin.symm j).val
  have eq : pos ∘ (embed ∘ y) = fun j =>
      (LinearIsometryEquiv.refl ℝ E) ((x ∘ σ) j) + C.shift t := by
    funext j
    simp only [Function.comp_apply,he,x,σ,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [lift,eq,reg.invariant,reg.symmetric]
  rfl

include reg in
theorem metric (n : ℕ) : Cluster.Metric (lift K n) := by
  intro x y h
  apply MetricInvariance.distances (K n) (reg.invariant n)
  intro i j
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    pos_dist,pos_dist]
  exact h i j

include reg in
theorem symmetric (n : ℕ) : Cluster.Symmetric (lift K n) :=
  fun x σ => reg.symmetric n σ (pos ∘ x)

end
end PairLab.MatchPair
