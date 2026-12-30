module

public import PairLab.Correlations

@[expose] public section

/-!
The W−W table after finite compression. An ordered pair of sites is a
label for its difference, so repeated differences give repeated coordinates.
The symmetry group acts on the original sites. It need not act on G.
-/
namespace PairLab.LocalTable
open Correlations Spectrum Slice Degree MvPolynomial
open scoped Classical
noncomputable section

variable {W G H : Type} [AddCommGroup G]

def offset (c : W → G) (d : W × W) : G := c d.1 - c d.2

def occ (c : W → G) (S : Finset W) (t : G) : ℚ :=
  if t ∈ S.image c then 1 else 0

omit [AddCommGroup G] in
theorem binary (c : W → G) (S : Finset W) (t : G) : occ c S t = 0 ∨ occ c S t = 1 := by
  unfold occ
  split <;> simp

theorem covered (c : W → G) (S : Finset W) : Covered (offset c) (occ c S) := by
  apply covered_of_support
  intro t ht
  have hm : t ∈ S.image c := by
    by_contra hn
    exact ht (ite_eq_right hn)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
  exact ⟨x, hx⟩

omit [AddCommGroup G] in
theorem occ_site (c : W → G) (inj : Function.Injective c) (S : Finset W) (i : W) :
    occ c S (c i) = if i ∈ S then 1 else 0 := by
  simp [occ, Finset.mem_image, inj.eq_iff]

omit [AddCommGroup G] in
theorem occupancy_read {α : Type} (c : W → G) (inj : Function.Injective c)
    (S : α → Finset W) (t : G) :
    Read (fun i => available (S i)) 1 (fun i => (occ c (S i) t : ℂ)) := by
  by_cases hit : ∃ x, c x = t
  · obtain ⟨x, rfl⟩ := hit
    refine ⟨⟨X x, by simp, ?_⟩, ⟨0, by simp, ?_⟩⟩
    · intro i
      simp only [eval_X, occ_site c inj]
      by_cases hx : x ∈ S i <;> simp [available, hx]
    · intro i
      simp
  · have hz (i : α) : occ c (S i) t = 0 := by
      apply ite_eq_right
      intro hm
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
      exact hit ⟨x, hx⟩
    simp only [hz, Rat.cast_zero]
    exact Read.const 0

variable [Fintype G]

/-- One fourth-order table in the original W variables for any family
of subsets. Empty off-list sites are converted to negative spins. -/
theorem table_on_sets {α : Type} (c : W → G) (inj : Function.Injective c) (S : α → Finset W) :
    ∃ C : Label (W × W) → Poly W, (∀ w, (C w).totalDegree ≤ 4) ∧
      (∀ i, GroupLayers.read C (available (S i)) = labelled (offset c) (occ c (S i))) ∧
      ∀ b, LayerData (fun i : {i // GroupLayers.read C (available (S i)) = b} =>
        available (S i.val)) (fun i t => 2 * occ c (S i.val) t - 1) :=
  labelled_spins (offset c) (fun i => available (S i)) (fun i => occ c (S i))
    (fun _ => covered c _) (fun _ => binary c _) (occupancy_read c inj S)

/-- No injectivity is needed for this direction. Every nonzero tuple
has all its relative displacements in the labelled difference list. -/
theorem full (c : W → G) {S T : Finset W}
    (he : labelled (offset c) (occ c S) = labelled (offset c) (occ c T)) :
    table (occ c S) = table (occ c T) :=
  full_of_labelled (covered c S) (covered c T) he

theorem matches_binary (c : W → G) {S T : Finset W}
    (he : labelled (offset c) (occ c S) = labelled (offset c) (occ c T)) :
    Matches (fun t => 2 * occ c S t - 1) (fun t => 2 * occ c T t - 1) :=
  Correlations.matches_binary (full c he)

theorem sum_sites (c : W → G) (inj : Function.Injective c) (S : Finset W)
    (w : Label (W × W)) :
    labelled (offset c) (occ c S) w =
      ∑ i ∈ S, ∏ j, (occ c S (c i + offset c (w.offset j)) : ℝ) := by
  rw [labelled_eq, ← Finset.sum_subset (Finset.subset_univ (S.image c)),
    Finset.sum_image inj.injOn]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [occ_site c inj, ite_eq_left hi, Rat.cast_one, one_mul]
  · intro t _ ht
    simp [occ, ht]

variable [Group H] [MulAction H W]

omit [Fintype G] in
/-- The only structural requirement on the compression is preservation
and reflection of the equalities of differences under this permutation. -/
theorem shift (c : W → G) (h : H)
    (pres : ∀ x y z w, c (h • x) - c (h • y) = c (h • z) - c (h • w) ↔
      c x - c y = c z - c w)
    (S : Finset W) (i : W) (d : W × W) :
    occ c (S.image (h • ·)) (c (h • i) + offset c (h • d)) =
      occ c S (c i + offset c d) := by
  have hm : c (h • i) + offset c (h • d) ∈ (S.image (h • ·)).image c ↔
      c i + offset c d ∈ S.image c := by
    rw [Finset.image_image, Finset.mem_image, Finset.mem_image]
    apply exists_congr
    intro j
    exact and_congr_right fun _ => by
      simpa only [Function.comp_apply, offset, Prod.smul_fst, Prod.smul_snd,
        sub_eq_iff_eq_add'] using pres j i d.1 d.2
  unfold occ
  by_cases h0 : c i + offset c d ∈ S.image c
  · rw [ite_eq_left h0, ite_eq_left (hm.mpr h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt hm.mp h0)]

theorem equivariant (c : W → G) (inj : Function.Injective c) (h : H)
    (pres : ∀ x y z w, c (h • x) - c (h • y) = c (h • z) - c (h • w) ↔
      c x - c y = c z - c w)
    (S : Finset W) :
    labelled (offset c) (occ c (S.image (h • ·))) =
      Characters.act h (labelled (offset c) (occ c S)) := by
  have forward (v : Label (W × W)) :
      labelled (offset c) (occ c (S.image (h • ·))) (h • v) =
      labelled (offset c) (occ c S) v := by
    have perm : Function.Injective (fun x : W => h • x) := (MulAction.toPerm h).injective
    rw [sum_sites c inj, sum_sites c inj, Finset.sum_image perm.injOn]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun q : ℚ => (q : ℝ)) (shift c h pres S i (v.offset j))
  funext w
  have he := forward (h⁻¹ • w)
  rw [smul_inv_smul] at he
  exact he

end
end PairLab.LocalTable
