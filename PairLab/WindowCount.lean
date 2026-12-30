module

public import PairLab.Clusters
public import PairLab.Isometry

@[expose] public section

/-!
An ordered window that detects the witness distance table contributes one
for each of its occupied copies. Anchoring the first point is a permutation
of cell translations, and the eight anchored orientations are distinct.
-/

namespace PairLab.Witness
open Geometry Physical Cluster
open scoped Classical
noncomputable section

/-- Subtracting the first point shifts the cell index by its negative
residue. No compatibility of the chosen section with addition is needed. -/
theorem copies_centered {n : ℕ} [NeZero n] (δ : Bool) {r : Reps}
    (hr : SectionOK r) (a : Positions n) :
    copies δ r (List.ofFn (centered a)) = copies δ r (List.ofFn a) := by
  have h : cellMoment δ (List.ofFn (centered a)) = cellMoment δ (List.ofFn a) := by
    rw [physical_cell δ _ r hr, physical_cell δ _ r hr]
    apply Fintype.sum_equiv (Equiv.subRight (CRT.reducePoint (a 0)))
    intro t
    rw [List.map_ofFn, List.map_ofFn]
    apply congrArg (fun f : Fin n → ℚ => (List.ofFn f).prod)
    funext i
    apply pattern_periodic
    change CRT.reducePoint (a i - a 0 + r t) =
      CRT.reducePoint (a i + r (t - CRT.reducePoint (a 0)))
    rw [red_add, red_add, red_sub, hr t, hr (t - CRT.reducePoint (a 0))]
    abel
  rw [copies_eq δ r hr, copies_eq δ r hr] at h
  exact_mod_cast h

/-- The only contributing forms are the eight centered poses.
Their diameter bound follows from the cutoff at an exact hit. -/
theorem ordered_pose_sum {W : Cluster.Kernel 32} {R : ℝ}
    (hk : Cluster.Metric W) (hc : Cluster.Cutoff W R)
    (hd : ∀ x : Fin 32 → Lattice, W (embed ∘ x) =
      if (∀ i j, sqLength crystalGram (embed (x i - x j)) =
        sqLength crystalGram (embed (pts i - pts j))) then 1 else 0)
    (δ : Bool) {r : Reps} (hr : SectionOK r) :
    ordered W δ r R = ∑ s : Signs3, (copies δ r (List.ofFn (pose s)) : ℝ) := by
  let anchor : Signs3 → Positions 32 := fun s => centered (pose s)
  have inj : Function.Injective anchor := anchored_injective
  have hit (s : Signs3) : W (embed ∘ anchor s) = 1 := by
    rw [hd, ite_eq_left]
    exact (table_iff_pose _).mpr ⟨s, fun i => by simp [anchor, centered]⟩
  have sub : Finset.univ.image anchor ⊆ forms 32 R := by
    intro a ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    refine (mem_forms _ _).mpr ⟨sub_self _, ?_, hc _ (by rw [hit]; exact one_ne_zero)⟩
    intro i j hij
    exact pose_injective s (sub_left_inj.mp
      (show pose s i - pose s 0 = pose s j - pose s 0 from hij))
  rw [ordered_eq hk δ hr R, ← Finset.sum_subset sub, Finset.sum_image inj.injOn]
  · apply Finset.sum_congr rfl
    intro s _
    rw [hit, one_mul]
    exact congrArg (fun m : ℕ => (m : ℝ)) (copies_centered δ hr (pose s))
  · intro a ha hmiss
    have miss : ¬ ∀ i j, sqLength crystalGram (embed (a i - a j)) =
        sqLength crystalGram (embed (pts i - pts j)) := by
      intro h
      obtain ⟨s, hs⟩ := (table_iff_pose a).mp h
      apply hmiss
      refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
      funext i
      have hi := hs i
      rw [((mem_forms R a).mp ha).1, sub_zero] at hi
      exact hi.symm
    rw [hd, ite_eq_right miss, zero_mul]

theorem ordered_gap {W : Cluster.Kernel 32} {R : ℝ}
    (hk : Cluster.Metric W) (hc : Cluster.Cutoff W R)
    (hd : ∀ x : Fin 32 → Lattice, W (embed ∘ x) =
      if (∀ i j, sqLength crystalGram (embed (x i - x j)) =
        sqLength crystalGram (embed (pts i - pts j))) then 1 else 0)
    {r : Reps} (hr : SectionOK r) :
    ordered W false r R - ordered W true r R = 1 := by
  rw [ordered_pose_sum hk hc hd false hr, ordered_pose_sum hk hc hd true hr]
  apply sub_eq_iff_eq_add'.mpr
  exact_mod_cast exact_pose_count_gap r hr

end
end PairLab.Witness
