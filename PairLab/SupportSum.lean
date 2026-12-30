module

public import PairLab.KernelLaw
public import PairLab.PhysicalSpace

@[expose] public section

/-! Group the unordered support sum by arity. The second sum in a
change of representatives may also contain supports with zero value. -/

namespace PairLab.SupportSum
open scoped Classical
noncomputable section

variable {E I Λ : Type} [NormedAddCommGroup E] [AddCommGroup Λ]
    (K : KernelLaw.Kernels E) (C : Packing.Cell I Λ E) (A : Finset (Periodize.Support I Λ))

def part (n : ℕ) := ∑ T ∈ A with T.card = n, KernelLaw.value K C.y T

theorem split_energy [Fintype I] (h : KernelLaw.Reps K C A)
    (small : ∀ n, 32 ≤ n → ∀ x, K n x = 0) :
    (∑ T ∈ A, KernelLaw.value K C.y T) / (Fintype.card I : ℝ) =
      ∑ n : ↥(Finset.Icc (2 : ℕ) 31), part K C A n.val / (Fintype.card I : ℝ) := by
  have maps : ∀ T ∈ A, T.card ∈ Finset.Icc (2 : ℕ) 31 := by
    intro T ht
    refine Finset.mem_Icc.mpr ⟨(h.1 T ht).1, ?_⟩
    by_contra! large
    exact (h.1 T ht).2.2 (small T.card large _)
  rw [Finset.sum_coe_sort _ (fun n => part K C A n / (Fintype.card I : ℝ)), ← Finset.sum_div]
  exact congrArg (· / (Fintype.card I : ℝ))
    (Finset.sum_fiberwise_of_maps_to (g := Finset.card) maps (KernelLaw.value K C.y)).symm

theorem via_relation {U V : Type} (A : Finset U) (B : Finset V) (f : U → ℝ) (g : V → ℝ)
    (r : U → V → Prop) (left : ∀ i ∈ A, ∃! j, j ∈ B ∧ r i j)
    (right : ∀ j ∈ B, g j ≠ 0 → ∃! i, i ∈ A ∧ r i j)
    (same : ∀ i ∈ A, ∀ j ∈ B, r i j → f i = g j) (nz : ∀ i ∈ A, f i ≠ 0) :
    ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  let F (i : U) (hi : i ∈ A) := (left i hi).exists.choose
  have spec (i : U) (hi : i ∈ A) : F i hi ∈ B ∧ r i (F i hi) := (left i hi).exists.choose_spec
  have eq (i : U) (hi : i ∈ A) : f i = g (F i hi) := same i hi _ (spec i hi).1 (spec i hi).2
  have hn (i : U) (hi : i ∈ A) : g (F i hi) ≠ 0 := (eq i hi).symm.trans_ne (nz i hi)
  let B' := B.filter fun j => g j ≠ 0
  have drop : ∑ j ∈ B', g j = ∑ j ∈ B, g j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj miss
    exact not_not.mp (fun ne => miss (Finset.mem_filter.mpr ⟨hj, ne⟩))
  refine Eq.trans ?_ drop
  refine Finset.sum_bij F (fun i hi => Finset.mem_filter.mpr ⟨(spec i hi).1, hn i hi⟩) ?_ ?_ eq
  · intro i hi k hk he
    exact (right _ (spec i hi).1 (hn i hi)).unique ⟨hi, (spec i hi).2⟩
      ⟨hk, by rw [he]; exact (spec k hk).2⟩
  · intro j hj
    obtain ⟨mem, ne⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hi, hr⟩ := (right j mem ne).exists
    exact ⟨i, hi, (left i hi).unique (spec i hi) ⟨mem, hr⟩⟩

end
end PairLab.SupportSum

