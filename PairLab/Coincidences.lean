module

public import PairLab.KernelLaw

@[expose] public section

/-!
Finite particles are indexed by labels. A collision of positions does not
identify their labels or discard any of the unordered supports.
-/
namespace PairLab.KernelLaw
open Filter
open scoped Classical ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- A small linear displacement with distinct velocities separates every
coincident pair and preserves the separation of the other finitely many pairs. -/
theorem dense_injective (I : Type) [Fintype I] :
    Dense {x : I → E | Function.Injective x} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let : Infinite E := Infinite.of_injective (fun r : ℝ => r • v) (smul_left_injective ℝ hv)
  let y : I ↪ E := (Fintype.equivFin I).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding E))
  intro x
  let f : ℝ → I → E := fun t i => x i + t • y i
  have cf (i : I) : Continuous (fun t => f t i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have h0 : f 0 = x := by ext i; simp [f]
    exact h0 ▸ (continuous_pi cf).continuousWithinAt.tendsto
  apply mem_closure_of_tendsto hf
  change ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ ⦃i j⦄, f t i = f t j → i = j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : x i = x j
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    intro e
    exact y.injective ((smul_right_inj hn).mp (add_left_cancel (by
      change x j + t • y i = x j + t • y j
      simpa only [f, h] using e)))
  · have hd : Tendsto (fun t => f t i - f t j) (𝓝[≠] (0 : ℝ)) (𝓝 (x i - x j)) :=
      (((continuous_apply i).tendsto x).comp hf).sub (((continuous_apply j).tendsto x).comp hf)
    filter_upwards [hd.eventually_ne (sub_ne_zero.mpr h)] with t ht
    exact fun e => False.elim (ht (sub_eq_zero.mpr e))

variable {K : Kernels E}

/-- The lower bound extends to all configurations by continuity, even
when several distinct labels refer to the same position. -/
theorem Stable.of_continuous (h : Stable K) (cont : ∀ n, Continuous (K n))
    (I : Type) [Fintype I] (x : I → E) :
    -(Fintype.card I : ℝ) ≤
      ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105, value K x T := by
  let total (z : I → E) :=
    ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105, value K z T
  have ct : Continuous total := by
    apply continuous_finsetSum
    intro T _
    exact (cont T.card).comp (continuous_pi fun j => continuous_apply (T.equivFin.symm j).val)
  have cl : IsClosed {z : I → E | -(Fintype.card I : ℝ) ≤ total z} :=
    isClosed_le continuous_const ct
  exact closure_minimal (fun z hz => h I z hz) cl (dense_injective I x)

theorem Stable.with_coincidences (h : Stable K) (smooth : ∀ n, ContDiff ℝ ∞ (K n))
    (I : Type) [Fintype I] (x : I → E) :
    -(Fintype.card I : ℝ) ≤
      ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105, value K x T :=
  h.of_continuous (fun n => (smooth n).continuous) I x

end
end PairLab.KernelLaw
