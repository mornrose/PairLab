module

public import PairLab.Kernel

@[expose] public section

namespace PairLab.Physical
open Geometry
noncomputable section

theorem pattern_binary (δ : Bool) (r : Lattice) :
    pattern δ r = 0 ∨ pattern δ r = 1 :=
  siteValue_binary (Probe.readSite 0 (Probe.activeAt r)) false false false δ origin

theorem pattern_periodic (δ : Bool) (r s : Lattice)
    (h : CRT.reducePoint r = CRT.reducePoint s) : pattern δ r = pattern δ s := by
  simp only [pattern, Probe.activeAt, h]

/-- Count cell translations of an ordered list for which every site is occupied. -/
def copies (δ : Bool) (rep : CRT.Cell → Lattice) (L : List Lattice) : ℕ :=
  (Finset.univ.filter fun t => L.all (fun r => decide (pattern δ (r + rep t) = 1))).card

theorem copies_eq (δ : Bool) (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) (L : List Lattice) :
    cellMoment δ L = (copies δ rep L : ℚ) := by
  rw [physical_cell δ L rep right]
  unfold copies
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro t _
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons, List.all_cons, ih]
    rcases pattern_binary δ (r + rep t) with h | h <;> simp [h]

theorem particles_eq_card (δ : Bool) (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) :
    particles δ =
      ((Finset.univ.filter fun t => pattern δ (rep t) = 1).card : ℚ) := by
  rw [particles, copies_eq δ rep right]
  simp only [copies, List.all_cons, List.all_nil, Bool.and_true, zero_add, decide_eq_true_eq]

def countedEnergy {K : List Space → ℝ} {k : ℕ} {R : ℝ} (h : KernelRange K k R)
    (δ : Bool) (rep : CRT.Cell → Lattice) : ℝ :=
  (∑ L ∈ kernelTerms h, kernelCoeff K L * (copies δ rep L : ℝ)) /
    ((Finset.univ.filter fun t => pattern δ (rep t) = 1).card : ℝ)

variable {K : List Space → ℝ} {k : ℕ} {R : ℝ}

theorem counted_eq (h : KernelRange K k R) (δ : Bool) (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) :
    countedEnergy h δ rep = kernelEnergy h δ := by
  unfold countedEnergy kernelEnergy perParticle total
  rw [particles_eq_card δ rep right, ← Finset.sum_coe_sort]
  simp only [copies_eq δ rep right, map_natCast, Rat.cast_natCast]

theorem counted_tie (h : KernelRange K k R) (symm : DistanceKernel K) (small : k ≤ 31)
    (rep₁ rep₂ : CRT.Cell → Lattice)
    (r₁ : ∀ t, CRT.reducePoint (rep₁ t) = t) (r₂ : ∀ t, CRT.reducePoint (rep₂ t) = t) :
    countedEnergy h false rep₁ = countedEnergy h true rep₂ := by
  rw [counted_eq h false rep₁ r₁, counted_eq h true rep₂ r₂, kernel_tie h symm small]

/-- The witness has a one-unit gap in the integer cell counts summed over the eight signs. -/
theorem exact_count_gap (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) :
    (∑ x, ∑ y, ∑ z, copies false rep (Probe.points.map (flip x y z))) =
    (∑ x, ∑ y, ∑ z, copies true rep (Probe.points.map (flip x y z))) + 1 := by
  have h := Lower.gap
  simp only [by_signs, copies_eq _ rep right] at h
  exact_mod_cast (sub_eq_iff_eq_add'.mp h)

end
end PairLab.Physical
