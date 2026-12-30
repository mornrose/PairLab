module

public import PairLab.Readout
public import PairLab.Probe
public import PairLab.Orbit

@[expose] public section

/-! Exact threshold on the two finite ensembles of periodic lattice observations. -/
namespace PairLab
noncomputable section
theorem full_gap (P : Profile) : full P.query false - full P.query true = 1 := by
  rw [full_eq, full_eq, P.gap]

theorem full_normalized_gap (P : Profile) :
    (full P.query false - full P.query true) / (Fintype.card Sample : ℚ) =
      1 / 21169958059348859502998584912584000 := by
  rw [full_gap, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, CRT.card_cell]
  norm_num

end
end PairLab

namespace PairLab.Lower
open Geometry
noncomputable section

def obs (δ : Bool) (t : Sample) (r : Lattice) : ℚ :=
  let w := CRT.coordinates t.2.2.2
  siteValue (Probe.readSite w.1 (Probe.activeAt r)) t.1 t.2.1 t.2.2.1 δ w

theorem binary (δ : Bool) (t : Sample) (r : Lattice) :
    obs δ t r = 0 ∨ obs δ t r = 1 := siteValue_binary _ _ _ _ _ _

theorem periodic (δ : Bool) (t : Sample) (r s : Lattice)
    (h : CRT.reducePoint r = CRT.reducePoint s) : obs δ t r = obs δ t s := by
  simp only [obs, Probe.activeAt, h]

theorem moment_eq (δ : Bool) (L : List Lattice) :
    Orbit.moment obs δ L = full (Probe.diagram L) δ := by
  unfold Orbit.moment full
  apply Finset.sum_congr rfl
  intro t _
  rw [Probe.diagram, readValue_pack, Probe.sites, List.map_map]
  rfl

theorem low (L : List Lattice) (small : L.length ≤ 31) :
    Orbit.moment obs false L = Orbit.moment obs true L := by
  rw [moment_eq, moment_eq]
  exact full_invisible _ fun v => (Probe.diagram_cost L v).trans small

theorem gap :
    Orbit.moment obs false Probe.points - Orbit.moment obs true Probe.points = 1 := by
  rw [moment_eq, moment_eq]
  exact full_gap Probe.profile

theorem normalized_gap :
    (Orbit.moment obs false Probe.points - Orbit.moment obs true Probe.points) /
      (Fintype.card Sample : ℚ) = 1 / 21169958059348859502998584912584000 := by
  rw [moment_eq, moment_eq]
  exact full_normalized_gap Probe.profile

theorem high : Orbit.moment obs false Probe.points ≠ Orbit.moment obs true Probe.points := by
  intro he
  have h := gap
  rw [he, sub_self] at h
  exact zero_ne_one h

theorem first_difference :
    (∀ L : List Lattice, L.length < 32 → Orbit.moment obs false L = Orbit.moment obs true L) ∧
    (∃ L : List Lattice, L.length = 32 ∧ L.Nodup ∧
      Orbit.moment obs false L - Orbit.moment obs true L = 1) :=
  ⟨fun L h => low L (Nat.le_of_lt_succ h),
   Probe.points, Probe.points_length, Probe.points_nodup, gap⟩

theorem no_relabel : ¬ Orbit.Relabels obs := Orbit.no_relabel high

/-- Every finite invariant real occupancy polynomial of degree at most 31
ties the ensembles, with any common positive particle count. -/
theorem obstruction {I : Type*} [Fintype I] (weight : I → ℝ) (query : I → List Lattice)
    (small : ∀ i, (query i).length ≤ 31) (E : Bool → ℝ)
    (invariant : ∀ d ω, Orbit.energy weight query (obs d ω) = E d)
    (particles : ℕ) :
    ¬ Orbit.Relabels obs ∧ E false / particles = E true / particles ∧
      ∀ d : Bool, ¬ E d / particles < E (!d) / particles :=
  Orbit.obstruction obs low ⟨Probe.points, Probe.points_length, high⟩
    weight query small E invariant particles

end
end PairLab.Lower
