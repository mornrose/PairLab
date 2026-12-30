module
public import PairLab.EnergySmooth
public import PairLab.EnergyLocal
public import PairLab.FrameWindow
public import PairLab.Fractions
@[expose] public section

namespace PairLab.PhysicalLaw
open Geometry Certificate EnergyLaw FrameWindow FlatWindows MvPolynomial
open scoped Classical ContDiff
noncomputable section

structure Params (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  frame : Fin 5 → E
  basis : Module.Basis (Fin 3) ℝ E
  base : Based basis frame
  site : Space → E
  Q : Finset Space
  width : ℝ
  inner : ℝ
  outer : ℝ
  cutoffRad : ℝ
  ρ : ℝ

namespace Params
variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (d : Params E) (s : Scheme Space Space B) (w : Coeff) (c : ℝ)

def probe (u : Fin 5 → E) (y : E) (z : Space) :=
  cutoff d.width (2*d.width) (dist y (T d.basis u (d.site z)) ^ 2)

def weight (u : Fin 5 → E) (y : E) (z : Space) :=
  if z ∈ d.Q then d.probe u y z else 0

theorem weight_in (u : Fin 5 → E) (y : E) (z : Space) (h : z ∈ d.Q) :
    d.weight u y z = d.probe u y z := ite_eq_left h

theorem weight_out (u : Fin 5 → E) (y : E) (z : Space) (h : z ∉ d.Q) :
    d.weight u y z = 0 := ite_eq_right h

def miss (u : Fin 5 → E) (y : E) :=
  cutoff d.inner d.outer (dist y (u 0) ^ 2) * (1 - ∑ z : d.Q, d.probe u y z.val)

def error (u : Fin 5 → E) (y : E) :=
  d.miss u y + ∑ z : d.Q, d.probe u y z.val * dist y (T d.basis u (d.site z.val)) ^ 4

def repel (y z : E) := cutoff d.ρ (2*d.ρ) (dist y z ^ 2)

def law : Law E Space Space B where
  s := s
  w := w
  gate := FrameWindow.gate d.frame d.cutoffRad
  weight := d.weight
  fixed u := defect d.frame u ^ 2
  error := d.error
  near := d.repel
  pressure := c

theorem smooth_dist (z : Space) :
    ContDiff ℝ ∞ (fun p : (Fin 5 → E) × E =>
      dist p.2 (T d.basis p.1 (d.site z)) ^ 2) := by
  simp only [dist_eq_norm]
  have h : ContDiff ℝ ∞ (fun p : (Fin 5 → E) × E => p.2 - T d.basis p.1 (d.site z)) :=
    contDiff_snd.sub ((T_smooth d.basis _).comp contDiff_fst)
  exact (h.norm_sq ℝ)

theorem smooth_probe (z : Space) :
    ContDiff ℝ ∞ (fun p : (Fin 5 → E) × E => d.probe p.1 p.2 z) :=
  (cutoff_smooth ..).comp (d.smooth_dist z)

theorem regular : (d.law s w c).Regular := by
  refine ⟨gate_smooth _ _, (defect_smooth _).pow 2, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ d.Q
    · simp only [law,weight,ite_eq_left hi]
      exact d.smooth_probe i
    · simp only [law,weight,ite_eq_right hi]
      exact contDiff_const
  · have hh : ContDiff ℝ ∞ (fun p : (Fin 5 → E) × E => dist p.2 (p.1 0) ^ 2) := by
      simp only [dist_eq_norm]
      have h : ContDiff ℝ ∞ (fun p : (Fin 5 → E) × E => p.2 - p.1 0) :=
        contDiff_snd.sub ((contDiff_apply ℝ _ (0:Fin 5)).comp contDiff_fst)
      exact (h.norm_sq ℝ)
    refine ContDiff.add (((cutoff_smooth ..).comp hh).mul
      (contDiff_const.sub (ContDiff.sum fun z _ => d.smooth_probe z.val))) ?_
    apply ContDiff.sum
    intro z _
    apply (d.smooth_probe z.val).mul
    simpa only [← pow_mul,show 2*2=4 by decide] using (d.smooth_dist z.val).pow 2
  · simp only [law,repel,dist_eq_norm]
    have h : ContDiff ℝ ∞ (fun p : E × E => p.1 - p.2) := contDiff_fst.sub contDiff_snd
    exact (cutoff_smooth ..).comp (h.norm_sq ℝ)

theorem covariant (g : E ≃ₗᵢ[ℝ] E) (t : E) :
    (d.law s w c).Preserves (fun y => t + g y) := by
  have aux (u : Fin 5 → E) (y : E) (i : Space) :
      d.probe (place g t u) (t + g y) i = d.probe u y i := by
    rw [probe,probe,T_covariant,dist_add_left,g.isometry.dist_eq]
  refine ⟨(fun u => gate_invariant d.frame u d.cutoffRad g t),?_,?_,?_,?_⟩
  · intro u y i
    change d.weight (place g t u) (t+g y) i = d.weight u y i
    simp only [weight,aux]
  · intro u
    exact congrArg (· ^ 2) (defect_place d.frame u g t)
  · intro u y
    change d.error (place g t u) (t+g y) = d.error u y
    simp only [error,miss,aux,T_covariant,dist_add_left,g.isometry.dist_eq]
    rw [place,dist_add_left,g.isometry.dist_eq]
  · intro x y
    change d.repel (t+g x) (t+g y) = d.repel x y
    rw [repel,repel,dist_add_left,g.isometry.dist_eq]

theorem translation : (d.law s w c).family.Translation := by
  intro t
  apply Law.invariant
  simpa only [show ∀ y : E, (LinearIsometryEquiv.refl ℝ E) y = y from fun _ => rfl, add_comm t] using
    d.covariant s w c (LinearIsometryEquiv.refl ℝ E) t

theorem orthogonal : (d.law s w c).family.Orthogonal := by
  intro g
  apply Law.invariant
  simpa only [zero_add] using d.covariant s w c g 0

def reach : ℝ := max d.outer (max (2*d.ρ) (∑ i, (‖d.frame i - d.frame 0‖ + 1)))

structure Sound : Prop where
  width : 0 < d.width
  rho : 0 < d.ρ
  inner : 0 ≤ d.inner
  outer : d.inner < d.outer
  cutoff : 0 < d.cutoffRad
  small : d.cutoffRad ≤ 1
  inset : ∀ z ∈ d.Q, ‖d.site z‖ + 3*d.width ≤ d.inner
  near : ∀ u, FrameWindow.gate d.frame d.cutoffRad u ≠ 0 →
    Close d.basis d.frame (d.Q.image d.site) d.width u

variable {d} (H : d.Sound)
include H

theorem reach_nonneg : 0 ≤ d.reach :=
  H.inner.trans (H.outer.le.trans (le_max_left _ _))

theorem vertex {u : Fin 5 → E} (h : gate d.frame d.cutoffRad u ≠ 0) (i : Fin 5) :
    dist (u i) (u 0) ≤ d.reach := by
  have small : defect d.frame u < 1 :=
    (gate_support _ _ H.cutoff h).trans_le (pow_le_one₀ H.cutoff.le H.small)
  rw [dist_eq_norm]
  refine (center_bound small i).trans ?_
  exact le_trans (Finset.single_le_sum (f := fun i => ‖d.frame i - d.frame 0‖ + 1)
    (fun _ _ => by positivity) (Finset.mem_univ i))
    ((le_max_right _ _).trans (le_max_right _ _))

theorem vanishing {u : Fin 5 → E} (h : gate d.frame d.cutoffRad u ≠ 0)
    (y : E) (far : d.reach < dist y (u 0)) :
    (∀ i, d.weight u y i = 0) ∧ d.error u y = 0 := by
  have hy := (le_max_left _ _ : d.outer ≤ d.reach).trans far.le
  obtain ⟨g,_,close⟩ := (H.near u h).placement
  have zero (i : Space) (hi : i ∈ d.Q) : d.probe u y i = 0 := by
    apply vanishes H.width.le (by linarith [H.width])
    have ht := dist_triangle y (T d.basis u (d.site i)) (u 0)
    have hu := dist_triangle (T d.basis u (d.site i)) (u 0 + g (d.site i)) (u 0)
    rw [dist_eq_norm (u 0 + g (d.site i)),add_sub_cancel_left,g.norm_map] at hu
    linarith only [hu,ht,H.inset i hi,close _ (Finset.mem_image_of_mem d.site hi),hy,H.outer]
  constructor
  · intro i
    unfold weight
    split
    · exact zero _ ‹_›
    · rfl
  · unfold error miss
    rw [vanishes H.inner H.outer hy,zero_mul,zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [zero _ i.property,zero_mul]

theorem local_energy : (d.law s w c).family.Local (2*d.reach) := by
  apply Law.locality _ (reach_nonneg H) (fun _ h => vertex H h) (fun _ h => vanishing H h)
  intro y z far
  change d.repel y z = 0
  have hr : 2 * d.ρ ≤ d.reach := (le_max_left _ _).trans (le_max_right _ _)
  exact vanishes H.rho.le (by linarith [H.rho]) (by rw [dist_comm]; exact hr.trans far.le)

/-- The Möbius kernels implement this *same* law on all finite clouds.
They are smooth also at coincidences, invariant under reflections and
uniformly bounded by a single constant across all arities. -/
theorem kernels (order : Verified.Order105 s w) :
    ∃ (K : ∀ n : ℕ, (Fin n → E) → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (K n)) ∧ (∀ n x, |K n x| ≤ C) ∧
      (∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x) ∧
      (∀ n (g : E ≃ₗᵢ[ℝ] E) t x, K n (fun i => g (x i) + t) = K n x) ∧
      (∀ n x (i j : Fin n), i ≠ j → 2*d.reach < dist (x i) (x j) → K n x = 0) ∧
      (∀ n, ¬ (2 ≤ n ∧ n ≤ 105) → ∀ x, K n x = 0) ∧
      ∀ (I : Type) [Fintype I] (x : I → E),
        (d.law s w c).value I x =
          ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
          K T.card (fun j => x (T.equivFin.symm j).val) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.of_basis d.basis
  let D := d.law s w c
  have ho : D.family.HasOrder := fun _ _ x => D.order x order
  obtain ⟨K,C,hC,sm,bd,pm,iso,cut,ar,_,val⟩ :=
    D.family.assemble ho (D.total_smooth (d.regular s w c)) (d.translation s w c)
      (d.orthogonal s w c) (local_energy s w c H)
  exact ⟨K,C,hC,sm,bd,pm,iso,cut,ar,val⟩

end Params
end
end PairLab.PhysicalLaw
