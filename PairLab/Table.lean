module
public import PairLab.Clusters
public import PairLab.OrbitSum
@[expose] public section

namespace PairLab.Cluster
open Geometry Physical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem flip_form (x y z : Bool) (R : ℝ) {a : Positions n} (ha : a ∈ forms n R) :
    Physical.flip x y z ∘ a ∈ forms n R := by
  obtain ⟨h0,hi,hd⟩ := (mem_forms _ _).mp ha
  apply (mem_forms _ _).mpr
  refine ⟨?_, (flip_twice x y z).injective.comp hi, ?_⟩
  · simp only [Function.comp_apply, h0]
    funext k
    fin_cases k <;> simp [Physical.flip, negIf]
  · intro i j
    simp only [dist2_lattice, Function.comp_apply, flip_isometry]
    simpa only [dist2_lattice] using hd i j

theorem forms_stable {K : Kernel n} (h : Metric K) (R : ℝ) :
    Stable (fun a : forms n R => K (embed ∘ a.val)) (fun a : forms n R => List.ofFn a.val) := by
  intro x y z
  let f : forms n R → forms n R := fun a =>
    ⟨Physical.flip x y z ∘ a.val, flip_form x y z R a.property⟩
  have hf : Function.Involutive f := by
    intro a
    apply Subtype.ext
    funext i
    exact flip_twice x y z (a.val i)
  refine ⟨hf.toPerm, ?_⟩
  intro a
  constructor
  · apply h
    intro i j
    rw [dist2_lattice, dist2_lattice]
    exact flip_isometry x y z (a.val i) (a.val j)
  · rw [List.map_ofFn]
    rfl
theorem ordered_total {K : Kernel n} (hk : Metric K) (δ : Bool) {r : Reps} (hr : SectionOK r)
    (R : ℝ) : ordered K δ r R =
      total (fun a : forms n R => K (embed ∘ a.val)) (fun a => List.ofFn a.val) δ := by
  rw [ordered_eq hk δ hr, ← Finset.sum_coe_sort]
  unfold total
  simp only [copies_eq δ r hr, map_natCast]

theorem ordered_tie {K : Kernel n} (hk : Metric K) (small : n ≤ 31)
    {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) (R : ℝ) :
    ordered K false r R = ordered K true t R := by
  rw [ordered_total hk false hr, ordered_total hk true ht]
  exact total_equal _ _ (forms_stable hk R) (fun i => by simpa using small)

/-- Each unordered physical support modulo the common period is counted once. -/
def energy (K : Kernel n) (δ : Bool) (r : Reps) (R : ℝ) : ℝ :=
  unordered K δ r R / (particles δ : ℝ)

theorem unordered_tie {K : Kernel n} (hk : Metric K) (hs : Symmetric K) (small : n ≤ 31)
    {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) (R : ℝ) :
    energy K false r R = energy K true t R := by
  have h := ordered_tie hk small hr ht R
  rw [factorial hk hs false hr, factorial hk hs true ht] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [energy, energy, same_particles, mul_left_cancel₀ hn h]

end
end PairLab.Cluster
