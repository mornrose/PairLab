module

public import PairLab.Clusters
public import PairLab.Unordered

@[expose] public section

/-! Unordered interactions count each finite cluster once modulo the common
period lattice. Reanchoring after a permutation preserves all pair distances. -/

namespace PairLab.Cluster
open Geometry Physical
noncomputable section

variable {n : ℕ} [NeZero n]

theorem tuples_family (n : ℕ) [NeZero n] (δ : Bool) {r : Reps} (hr : SectionOK r)
    (R : ℝ) : Unordered.Family r (tuples n δ r R) := by
  refine ⟨hr, fun x hx => ((mem_tuples δ hr R x).mp hx).1,
    fun x hx => ((mem_tuples δ hr R x).mp hx).2.1, ?_⟩
  intro x hx σ
  obtain ⟨hi, _, hd, hc⟩ := (mem_tuples δ hr R x).mp hx
  apply (mem_tuples δ hr R _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Unordered.normalize_eq]
    intro i j hij
    exact σ.injective (hi (add_right_cancel hij))
  · rw [Unordered.normalize, sub_self, zero_add, hr]
  · intro i j
    rw [Unordered.normalize_eq]
    exact (dist2_move (x ∘ σ) (Unordered.offset r (x ∘ σ)) i j).trans_le (hd (σ i) (σ j))
  · intro i
    rw [Unordered.normalize_eq]
    refine (pattern_periodic δ _ (x (σ i)) ?_).trans (hc (σ i))
    rw [red_add, Unordered.offset_period hr, add_zero]
    rfl

def unordered (K : Kernel n) (δ : Bool) (r : Reps) (R : ℝ) : ℝ :=
  ∑ x ∈ Unordered.representatives (tuples n δ r R), K (embed ∘ x)

theorem factorial {K : Kernel n} (hk : Metric K) (hs : Symmetric K) (δ : Bool)
    {r : Reps} (hr : SectionOK r) (R : ℝ) :
    ordered K δ r R = (n.factorial : ℝ) * unordered K δ r R := by
  refine Unordered.sum_factorial (tuples_family n δ hr R) (fun x => K (embed ∘ x)) ?_
  intro x _ σ t _
  exact (metric_move hk (x ∘ σ) t).trans (hs (embed ∘ x) σ)

/-- Sum over all labelings with the spatial sign-group normalization. -/
def sym8 (K : Kernel n) (x : Shape n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), K (x ∘ σ)) / 8

theorem sym8_sum {K : Kernel n} (hk : Metric K) (δ : Bool) {r : Reps}
    (hr : SectionOK r) (R : ℝ) :
    unordered (sym8 K) δ r R = ordered K δ r R / 8 := by
  unfold unordered ordered sym8
  rw [Unordered.sum_permutations (tuples_family n δ hr R) (fun x => K (embed ∘ x))]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro σ _
  rw [Unordered.normalize_eq]
  exact (metric_move hk (x ∘ σ) (Unordered.offset r (x ∘ σ))).symm

end
end PairLab.Cluster
