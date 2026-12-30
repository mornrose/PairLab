module

public import PairLab.ReferenceLaw
public import PairLab.OrbitLaw

@[expose] public section

/-! The output is one actual uniform family of smooth bounded interactions.
Its energy is computed from ordered frame prices and an optional repulsion
term. Every prescribed initial query survives the choice of inspection ball. -/
namespace PairLab.Construction
open Geometry FrameMatrix Periodic Verified Assembled Certificate PhysicalLaw
open scoped Classical ContDiff
noncomputable section
variable {B E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype B] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B}

def Realizes (d : Params E) (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) :=
  ∃ (K : ∀ n : ℕ, (Fin n → E) → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ContDiff ℝ ∞ (K n)) ∧ (∀ n x, |K n x| ≤ C) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x) ∧
    (∀ n (g : E ≃ₗᵢ[ℝ] E) t x, K n (fun i => g (x i) + t) = K n x) ∧
    (∀ n x (i j : Fin n), i ≠ j → 2*d.reach < dist (x i) (x j) → K n x = 0) ∧
    (∀ n, ¬ (2 ≤ n ∧ n ≤ 105) → ∀ x, K n x = 0) ∧
    ∀ (I : Type) [Fintype I] (x : I → E),
      (d.law sch w c).value I x =
        ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
        K T.card (fun j => x (T.equivFin.symm j).val)

variable (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t)

def Reference (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) : Prop :=
  ∃ P : s.Index → Finset E, (∀ j y,
    y ∈ P j ↔ y ∈ physical L a ∧ dist y (Template.placed s j 0) ≤ p.outer) ∧
    Template.targetEnergy s p sch w c P = 0

def PeriodicIdentity (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) : Prop :=
  ∀ (K Λ : Type) [Fintype K] [AddCommGroup Λ] [IsAddTorsionFree Λ]
    (C : Packing.Cell K Λ E),
    OrbitLaw.Exact (p.params.law sch w c) C.y (C.ball p.params.reach)

def Data (sch : Scheme Space Space W) (w : Coeff) : Prop :=
  Calibrated sch w ∧ Order105 sch w ∧ LocalSelection sch w ∧
  (∀ c, Realizes p.params sch w c ∧ Reference s p sch w c ∧ PeriodicIdentity s p sch w c)

def Trained (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t)
    (δ : ℝ) : Prop :=
  letI := s.coordinateAction
  letI := s.enumeration
  let h := Periodic.order s.group a
  ∃ (n : ℕ) (_ : n ≤ 48) (W : Type) (o : Degree.Orientation Space Space W)
    (r : Prepared a s.direction s.root n h o) (inp : Inputs Space h),
    ClosedWindow.start a o h ⊆ p.Q ∧
    inp.g = retainedCount a s.direction ∧ inp.ε = δ ∧
    inp.table = WindowInputs.table p.Q ∧ inp.compactSet = WindowInputs.cube p.Q ∧
    SelectedTable a s.direction s.root p.Q n o r inp ∧
    (∀ v, Rooted.Boolean v → (MvPolynomial.eval v inp.P = 0 ↔
      LocalModel.View s.group RealData.q (RealData.b a) a p.Q v)) ∧
    ∃ w : Coeff, Data s p (plan r inp) w

/-- The target spacing also kills the repulsion, whose coefficient can be
chosen after the unpressurized kernels and their uniform bound are known. -/
def ReadyFor (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t) : Prop :=
  p.params.Sound ∧
  (∀ y ∈ physical L a, ∀ z ∈ physical L a, y ≠ z → 2 * p.params.ρ ≤ dist y z) ∧
  ∀ δ : ℝ, 0 < δ → Trained s p δ

theorem calibrate_plan
    (full : PairStabilizer.Full (RealData.b a))
    (hp : letI := s.coordinateAction
          0 < Periodic.order s.group a)
    (he : letI := s.coordinateAction
          Even (Periodic.order s.group a))
    {n : ℕ} (hi : n ≤ 48)
    {o : Degree.Orientation Space Space W}
    (r : letI := s.coordinateAction
         Prepared a s.direction s.root n (Periodic.order s.group a) o)
    (sub : letI := s.coordinateAction
           ClosedWindow.start a o (Periodic.order s.group a) ⊆ p.Q)
    {δ : ℝ} (hd : 0 < δ) : Trained s p δ := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  obtain ⟨inp,count,ep,ht,hk,cover,st,hx⟩ :=
    ClosedWindow.place_table s.periodicSystem.s full s.root_mem r i sub s.identity δ hd
  obtain ⟨w,hw,deg,sel⟩ := Result.conditional105 r inp hp he hi
  refine ⟨n,hi,W,o,r,inp,sub,count,ep,ht,hk,st,hx,w,hw,deg,sel,?_⟩
  intro c
  exact ⟨Params.kernels _ _ c p.sound deg, Template.reference s p w c st count cover,
    fun _ _ _ _ _ C => OrbitLaw.physical _ _ c p.sound deg C⟩

/-- No granted division-ring embedding, integral model or list of orientations
appears among the hypotheses. Bounds on the radius of the observations may
be chosen *after* the finite orientation queries have been determined. -/
theorem build (L : Module.Basis (Fin 3) ℝ E) (a : B → Space) (i : B)
    (sep : ∀ j k r, a j - a k = embed r → j = k)
    (full : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
      ∃ r : Lattice, embed r = v) (N : ℤ) :
    ∃ s : FiveSystem.Setup L a i, N < s.t ∧
      ∃ initial : Finset Space, anchors a ⊆ initial ∧
        ∀ (V : Finset Space) (lower cap : ℝ), 0 < cap →
        ∃ p : Template.Plan L a s.u s.t, initial ∪ V ⊆ p.Q ∧
          lower < p.R ∧ p.ε < cap ∧ ReadyFor s p := by
  obtain ⟨s,ht,cert⟩ := Fractions.finite105 L a i sep full N
  let _ := s.coordinateAction
  let _ := s.enumeration
  obtain ⟨pos,even,_,_,n,_,idx,_,_,_,_,W,o,r,_⟩ := cert
  let init := ClosedWindow.start a o (Periodic.order s.group a)
  refine ⟨s,ht,init,ClosedWindow.start_anchors (Finset.Subset.refl _),?_⟩
  intro V lower cap hcap
  obtain ⟨σ,hs,distances,_⟩ := Template.spacing L a ∅
  obtain ⟨p,sub,large,small⟩ := Template.prepare s (init ∪ V) lower
    (lt_min hcap (show 0 < σ / 8 by positivity))
  obtain ⟨hc,hσ⟩ := lt_min_iff.mp small
  refine ⟨p,sub,large,hc,p.sound,?_,fun δ hd => calibrate_plan s p
    ((RealData.full_iff a).mpr full) pos even idx r (Finset.subset_union_left.trans sub) hd⟩
  intro y hy z hz ne
  change 2 * (4 * p.ε) ≤ _
  linarith only [hσ,distances y hy z hz ne]

end
end PairLab.Construction
