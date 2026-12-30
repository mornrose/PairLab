module

public import PairLab.Geometry
public import PairLab.Combined

@[expose] public section

/-!
Selector summation at modulus 53.  The 32 exceptional layers are the actual
coordinate triples of the construction.  Each nonzero translation moves at least
one of those layers outside the selector.

The interface 'Profile' takes, as data, the diagram read at each selector shift.
The zero-shift offsets and the per-layer cardinality bound are explicit hypotheses.
-/
namespace PairLab

open Geometry
noncomputable section

abbrev Shift := Layer 53
def overlap (v : Shift) : Finset Shift :=
  (selector 53).filter (fun c => c + v ∈ selector 53)

theorem strict_loss {v : Shift} (hv : v ≠ 0) : (overlap v).card ≤ 31 := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  obtain ⟨c,hc,hmiss⟩ := selector_not_periodic (p := 53) (by decide) v hv
  have hsub : overlap v ⊂ selector 53 := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    exact hmiss (Finset.mem_filter.mp (h hc)).2
  have hlt := Finset.card_lt_card hsub
  rw [selector_card (by decide : 17 ≤ 53)] at hlt
  omega

structure Profile where
  query : Shift → Diagram
  exact_zero : query 0 = designated
  layer_bound : ∀ v, (query v).cost ≤ (overlap v).card

theorem Profile.gap (P : Profile) :
    (∑ v, (P.query v).sum false) - (∑ v, (P.query v).sum true) = 1 := by
  refine shifted_gap 0 _ P.exact_zero ?_
  intro v hv
  exact (P.layer_bound v).trans (strict_loss hv)

-- Index in the integer lattice, after discarding unused CRT coordinates.
def cellIndex : ℕ :=
  (2*53*(3*5*7))^3 * (11*13*17*19*23*29)^2 * 31*37*41*43

theorem index_value :
    cellIndex = 2646244757418607437874823114073000 := by decide

theorem Profile.normalized_gap (P : Profile) :
    ((∑ v, (P.query v).sum false) - (∑ v, (P.query v).sum true)) /
      (8 * (cellIndex : ℚ)) = 1 / 21169958059348859502998584912584000 := by
  rw [P.gap, index_value]
  norm_num

/-- The lower-bound energy interface only requires a cardinality estimate
    on every cluster query, independently for each selector translation. -/
def LowBody (δ : Bool) (read : List (ℝ × (Shift → Diagram))) : ℝ :=
  (read.map fun row => row.1 * (∑ v, ((row.2 v).sum δ : ℝ))).sum

theorem same_low_body (read : List (ℝ × (Shift → Diagram)))
    (budget : ∀ row ∈ read, ∀ v, (row.2 v).cost ≤ 31) :
    LowBody false read = LowBody true read := by
  unfold LowBody
  refine congrArg List.sum (List.map_congr_left ?_)
  intro row hr
  exact congrArg (fun x : ℝ => row.1 * x) (Finset.sum_congr rfl fun v _ =>
    congrArg (fun q : ℚ => (q : ℝ)) ((row.2 v).invisible (budget row hr v)))

end
end PairLab
