module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Uniform samples may index all cell translations and the eight axis reflections.
The energy is evaluated on one sample. Only the whole energy must be invariant.
Using lists permits repeated sites, including collisions modulo the period.
-/

namespace PairLab.Orbit
noncomputable section

variable {Ω X I : Type*} [Fintype Ω] [Fintype I]

def moment (obs : Bool → Ω → X → ℚ) (d : Bool) (L : List X) : ℚ :=
  ∑ ω, (L.map (obs d ω)).prod

/-- A geometric registration must separately be shown to induce a relabelling. -/
def Relabels (obs : Bool → Ω → X → ℚ) : Prop :=
  ∃ e : Ω ≃ Ω, ∀ ω x, obs false ω x = obs true (e ω) x

theorem no_relabel {obs : Bool → Ω → X → ℚ} {L : List X}
    (gap : moment obs false L ≠ moment obs true L) : ¬ Relabels obs := by
  rintro ⟨e, he⟩
  apply gap
  unfold moment
  apply Fintype.sum_equiv e
  intro ω
  rw [funext (he ω)]

def energy (weight : I → ℝ) (query : I → List X) (row : X → ℚ) : ℝ :=
  ∑ i, weight i * (Rat.castHom ℝ) ((query i).map row).prod

theorem sum_energy (obs : Bool → Ω → X → ℚ) (d : Bool)
    (weight : I → ℝ) (query : I → List X) :
    (∑ ω, energy weight query (obs d ω)) =
      ∑ i, weight i * (Rat.castHom ℝ) (moment obs d (query i)) := by
  unfold energy moment
  rw [Finset.sum_comm]
  simp only [map_sum, Finset.mul_sum]

theorem equal_energy [Nonempty Ω] (obs : Bool → Ω → X → ℚ)
    (low : ∀ L : List X, L.length ≤ 31 → moment obs false L = moment obs true L)
    (weight : I → ℝ) (query : I → List X) (small : ∀ i, (query i).length ≤ 31)
    (E : Bool → ℝ) (invariant : ∀ d ω, energy weight query (obs d ω) = E d) :
    E false = E true := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  have hf := sum_energy obs false weight query
  have ht := sum_energy obs true weight query
  simp only [invariant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf ht
  rw [hf, ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [low _ (small i)]

/-- On a finite cell, equal particle counts follow from the singleton queries
when the total occupancy is independent of the sample within each pattern. -/
theorem equal_count [Nonempty Ω] [Fintype X] (obs : Bool → Ω → X → ℚ)
    (low : ∀ L : List X, L.length ≤ 31 → moment obs false L = moment obs true L)
    (N : Bool → ℝ) (count : ∀ d ω, (∑ x, (obs d ω x : ℝ)) = N d) :
    N false = N true := by
  apply equal_energy obs low (fun _ : X => 1) (fun x => [x])
    (by intro x; change 1 ≤ 31; decide) N
  intro d ω
  simpa [energy] using count d ω

/-- A degree-32 discrepancy precludes relabelling, while no invariant polynomial
of degree at most 31 strictly prefers either pattern per particle. -/
theorem obstruction (obs : Bool → Ω → X → ℚ)
    (low : ∀ L : List X, L.length ≤ 31 → moment obs false L = moment obs true L)
    (high : ∃ L : List X, L.length = 32 ∧ moment obs false L ≠ moment obs true L)
    (weight : I → ℝ) (query : I → List X) (small : ∀ i, (query i).length ≤ 31)
    (E : Bool → ℝ) (invariant : ∀ d ω, energy weight query (obs d ω) = E d)
    (particles : ℕ) :
    ¬ Relabels obs ∧ E false / particles = E true / particles ∧
      ∀ d : Bool, ¬ E d / particles < E (!d) / particles := by
  obtain ⟨L, _, gap⟩ := high
  have : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    exact gap (by simp only [moment, Finset.sum_of_isEmpty])
  have same := equal_energy obs low weight query small E invariant
  refine ⟨no_relabel gap, by rw [same], ?_⟩
  intro d
  cases d <;> simp [same]

end
end PairLab.Orbit
