module
public import PairLab.Upper
public import PairLab.Evaluation
public import PairLab.PhysicalSpace
@[expose] public section

/-! The lower assertion is unconditional. The upper reduction starts from a
finite exact-view model. Geometry and selector hypotheses remain explicit. -/
namespace PairLab.Result
open Orientation Certificate Assembled MvPolynomial
open scoped Classical
noncomputable section

variable {G X B I W : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
  [Fintype B] [Fintype I] {D : B → Set X} {p : I → G} {v : I → X → ℝ}
  {n h : ℕ} {o : Degree.Orientation X X W}
  (r : Ready D p v n h o) (b : Inputs X h)

/-- On the reference views the H-alignment test is *derived* from the
orientation filter. Only the occupancy selector has to vanish on retained
views. Inactive views are not required to pass that selector. -/
theorem exact_reference {U : Type} [Fintype U] [DecidableEq U]
    (O : Observations (plan r b) I U) {w : Coeff} (hw : Calibrated (plan r b) w)
    (cap : capacity (plan r b) O) (size : Fintype.card U = b.m)
    (num : (Finset.univ.filter (fun i => Agree D (p i) 1)).card = b.g)
    (views : O.v = v) (exactG : ∀ i, eval (O.v i) (O.G i) = 0)
    (target : ∀ i, Agree D (p i) 1 → eval (v i) b.P = 0 ∧ O.gate i = 1) :
    (localCell (plan r b) O w).energy = 0 := by
  have retained (i : I) : A (plan r b) (O.v i) ≠ 0 ↔ Agree D (p i) 1 := by
    change eval (O.v i) (o.poly o.pair) ≠ 0 ↔ _
    rw [views,r.correct]
    by_cases hi : Agree D (p i) 1 <;> simp [selected,hi]
  apply target_zero (plan r b) O hw cap size _ exactG
  · intro i
    rw [views]
    exact r.common i
  · intro i hi
    obtain ⟨hz,hg⟩ := target i ((retained i).mp hi)
    rw [views] at hi ⊢
    exact ⟨r.test b i hi hz,hg⟩
  · refine Eq.trans (congrArg Finset.card ?_) num
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, retained]

omit [Fintype I] in
/-- A single coefficient choice handles every finite availability table
and every nonempty competing observation system satisfying the local geometry
and capacity conditions. The type of the particle labels can vary. -/
theorem conditional105 (hp : 0 < h) (he : Even h) (hi : n ≤ 48) :
    ∃ w : Coeff, Calibrated (plan r b) w ∧
      (∀ (P F : Type) (frames : Finset F) (data : F → Evaluation.Frame P X)
        (roots : Finset P) (neighbours : P → Finset P) (θ : P → P → ℝ) (pressure : ℝ),
        ∃ c : Finset P → ℝ, ∀ S, (∑ a ∈ frames, (data a).value (plan r b) w S) +
        pressure * (∑ i ∈ roots, Degree.crowd i (neighbours i) (θ i) S) =
        ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T) ∧
      (∀ (F U Y : Type) [Fintype F] [Fintype U] [DecidableEq U] [Nonempty U]
        (O : Observations (plan r b) F U), capacity (plan r b) O →
        ∀ (C : Ledger.Pattern Y) (T : Set (Ledger.Pattern Y)),
        let L := localCell (plan r b) O w
        (∀ f, L.Accurate f → ∃ a : Ledger.Atlas F Y,
          a.LocalGeometry L C ∧ a.placed 0 f ∧ a.view 0 f ∈ T) →
        0 ≤ L.energy ∧ (C ∉ T → 0 < L.energy)) := by
  obtain ⟨w,hw⟩ := calibrate (plan r b)
  refine ⟨w, hw, ?_, ?_⟩
  · intro P F
    exact Evaluation.assembled (P := P) (F := F) (plan r b) w hp he hi r.valid b.small
  · intro F U Y _ _ _ _ O cap C T L charts
    exact ⟨(lower_and_rigidity _ O hw cap).1, selects _ O hw cap C T charts⟩

end
end PairLab.Result
