module
public import PairLab.ClosedWindow
public import PairLab.Template
@[expose] public section

namespace PairLab.Template
open FrameMatrix FrameWindow PhysicalLaw Geometry Certificate Assembled Periodic
open scoped Classical
noncomputable section

variable {E B W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
    {v : Fin 3 → Space} {t : ℤ}

namespace Plan
variable (p : Plan L a v t)

def params : Params E where
  frame := template L v t
  basis := p.basis
  base := p.based
  site := L.equivFun.symm
  Q := p.Q
  width := p.ε
  inner := p.R
  outer := p.outer
  cutoffRad := min 1 p.width
  ρ := 4*p.ε

theorem small : 0 < p.params.cutoffRad := lt_min one_pos p.width_pos

theorem sound : p.params.Sound :=
  ⟨p.positive, mul_pos (by norm_num) p.positive,p.radius_pos.le,p.collar,p.small,
    min_le_left _ _,p.inset,fun u h => (p.window _ p.small (min_le_right ..) u h).1⟩

variable (sch : Scheme Space Space W) (w : Coeff) (c : ℝ)
  {P : Type} [Fintype P] (u : Fin 5 → E) (x : P → E)

theorem readings :
    (fun i => ∑ k, p.params.weight u (x k) i) = Periodic.raw (p.scene u x) := by
  funext i
  by_cases hi : i ∈ p.Q
  · simp only [Periodic.raw,dite_eq_left hi]
    exact Finset.sum_congr rfl fun _ _ => p.params.weight_in _ _ _ hi
  · simp only [Periodic.raw,dite_eq_right hi]
    exact Finset.sum_eq_zero fun _ _ => p.params.weight_out _ _ _ hi

theorem geo :
    (p.params.law sch w c).fixed u + ∑ k, p.params.error u (x k) = (p.scene u x).penalty := by
  unfold Params.error
  rw [Finset.sum_add_distrib,← add_assoc]
  rfl

theorem local_price :
    (p.params.law sch w c).localPrice x u Finset.univ =
      price sch w (gate (template L v t) p.params.cutoffRad u)
        (MvPolynomial.C (p.scene u x).penalty) (Periodic.raw (p.scene u x)) := by
  unfold EnergyLaw.Law.localPrice EnergyLaw.Law.cost
  change price sch w _ (MvPolynomial.C ((p.params.law sch w c).fixed u +
    ∑ k, p.params.error u (x k))) (fun i => ∑ k, p.params.weight u (x k) i) = _
  rw [p.geo sch w c, p.readings]
  rfl

end Plan

variable [Fintype B] {i : B} (s : FiveSystem.Setup L a i)
    (p : Plan L a s.u s.t)

theorem true_cost (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) (j : s.Index) :
    letI := s.coordinateAction
    ∃ P : Finset E, (∀ y, y ∈ P ↔ y ∈ physical L a ∧ dist y (placed s j 0) ≤ p.outer) ∧
      (p.params.law sch w c).localPrice (fun y : P => y.val) (placed s j) Finset.univ =
        price sch w 1 (MvPolynomial.C 0)
          (WindowInputs.mask p.Q (CommonRead.view a s.direction s.root j)) := by
  let _ := s.coordinateAction
  obtain ⟨P,hP,_,_,zero,hv⟩ := placed_reference s p j
  have gate1 : gate (template L s.u s.t) p.params.cutoffRad (placed s j) = 1 := by
    apply gate_one _ _ p.small
    rw [placed,defect_place,(defect_zero_iff _ _).mpr (fun _ _ => rfl)]
    exact sq_nonneg _
  refine ⟨P,hP,?_⟩
  rw [p.local_price, zero,gate1]
  apply congrArg (price sch w 1 (MvPolynomial.C 0))
  funext z
  unfold Periodic.raw WindowInputs.mask
  split
  · next h =>
    exact hv ⟨z,h⟩
  · rfl

def targetEnergy (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) (P : s.Index → Finset E) :
    ℝ :=
  letI := s.enumeration
  (Fintype.card B : ℝ) + ∑ j : s.Index,
    (p.params.law sch w c).localPrice (fun y : P j => y.val) (placed s j) Finset.univ

theorem reference (w : Coeff) (c : ℝ) {n : ℕ} {o : Degree.Orientation Space Space W} :
    letI := s.coordinateAction
    letI := s.enumeration
    ∀ {r : Prepared a s.direction s.root n (Periodic.order s.group a) o}
      {b : Inputs Space (Periodic.order s.group a)},
      SelectedTable a s.direction s.root p.Q n o r b →
      b.g = retainedCount a s.direction →
      WindowInputs.queries ∅ o (Periodic.order s.group a) b.P ⊆ p.Q →
      ∃ P : s.Index → Finset E, (∀ j y,
        y ∈ P j ↔ y ∈ physical L a ∧ dist y (placed s j 0) ≤ p.outer) ∧
        targetEnergy s p (plan r b) w c P = 0 := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  intro r b st count cover
  choose P hP hcost using true_cost s p (plan r b) w c
  refine ⟨P,hP,?_⟩
  unfold targetEnergy
  simp_rw [hcost]
  exact target_sum st count cover w

end
end PairLab.Template
