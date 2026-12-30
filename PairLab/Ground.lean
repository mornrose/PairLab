module

public import PairLab.DenseLaw
public import PairLab.TargetCell
public import PairLab.Recenter
public import PairLab.Incidence

@[expose] public section

/-! The local price, occupation test and dense-competitor estimate are
combined before choosing a competitor. -/
namespace PairLab.Ground
open Geometry FrameMatrix Candidate Certificate Packing Periodic Verified Assembled
open scoped Classical
noncomputable section

variable {B E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B}

/-- Rigid copies of the whole point set, including reflections. -/
def copies (X : Set E) : Set (Set E) :=
  {Y | ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ y : E, x + O y ∈ Y ↔ y ∈ X}

variable [Fintype B] (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t)
    (sch : Scheme Space Space W) (w : Coeff) (c : ℝ)

def Wins (sep : TargetCell.Separated a) :=
  Order105 sch w ∧ total p (TargetCell.cell L a sep) sch w c = 0 ∧
  ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] (C : Cell I Λ E),
    0 ≤ total p C sch w c ∧
    (Nonempty I → total p C sch w c = 0 → cloud C ∈ copies (physical L a))

theorem select (sep : TargetCell.Separated a)
    (full : PairStabilizer.Full (RealData.b a))
    (gap : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 2 * p.params.ρ ≤ dist x y)
    (ok : Tests p sch w) (ord : Order105 sch w)
    (ref : ∀ c, Construction.Reference s p sch w c)
    (room : Detection.Room p (sch.o.poly sch.o.pair))
    (used : WindowInputs.used (sch.o.poly sch.o.pair) ⊆ p.Q)
    (count : ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] (C : Cell I Λ E),
      Detection.Apart (cloud C) p.ε → TestCount p C sch)
    (view : letI := s.coordinateAction
            ∀ z ∈ sch.S, accepts sch z →
              LocalModel.View s.group RealData.q (RealData.b a) a p.Q z) :
    ∃ c : ℝ, 0 < c ∧ Wins s p sch w c sep := by
  let _ := s.coordinateAction
  obtain ⟨c,hc,ctrl⟩ := DenseLaw.controls sch w p.sound ord
  refine ⟨c,hc,ord,?_,?_⟩
  · unfold total region
    rw [TargetCell.calibrated_fee sep s p sch w c gap (ref c), add_neg_cancel]
  intro I Λ _ _ C
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨by simp [total],fun ne => (not_nonempty_iff.mpr empty ne).elim⟩
  | inr inst =>
    suffices h : 0 ≤ total p C sch w c ∧
        (total p C sch w c = 0 → cloud C ∈ copies (physical L a)) from
      ⟨h.1,fun _ => h.2⟩
    apply ctrl.select C
    intro J _ non Y far
    have apart : Detection.Apart (cloud Y) p.ε := far
    obtain ⟨le,imp⟩ := ledger ok apart (count J Λ Y apart)
    refine ⟨le,fun eq => ?_⟩
    obtain ⟨start,checked⟩ := imp eq
    apply Recenter.congruent Y s p (sch.o.poly sch.o.pair) full apart room used _ (start non)
    intro f hf
    obtain ⟨pass,geo⟩ := checked f hf
    exact ⟨geo,view _ (bits ok apart f pass.1) pass.2⟩


/-- One physical law, including a single positive repulsion coefficient,
works for every periodic cell. -/
theorem construct (L : Module.Basis (Fin 3) ℝ E) (a : B → Space) (i : B)
    (sep : TargetCell.Separated a) (full : PairStabilizer.Full (RealData.b a)) :
    ∃ (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t)
      (W : Type) (sch : Scheme Space Space W) (w : Coeff) (c : ℝ),
      0 < c ∧ Wins s p sch w c sep := by
  obtain ⟨s,_,cert⟩ := Fractions.finite105 L a i sep ((RealData.full_iff a).mp full) 0
  let _ := s.coordinateAction
  let _ := s.enumeration
  obtain ⟨pos,even,_,_,n,_,idx,_,_,_,_,W,o,r,_⟩ := cert
  let init := ClosedWindow.start a o (Periodic.order s.group a)
  let q := o.poly o.pair
  obtain ⟨σ,hs,distances,_⟩ := Template.spacing L a ∅
  obtain ⟨p,sub,large,small,used,room⟩ := Detection.prepare q s init
    (ApproxPatch.required s init) (lt_min one_pos (show 0 < σ / 8 by positivity))
  obtain ⟨hc,hσ⟩ := lt_min_iff.mp small
  have gap : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 2 * p.params.ρ ≤ dist x y := by
    intro x hx y hy ne
    change 2 * (4 * p.ε) ≤ _
    linarith only [hσ,distances x hx y hy ne]
  have incl : anchors a ⊆ init := ClosedWindow.start_anchors (Finset.Subset.refl _)
  have uses : WindowInputs.used q ⊆ init := ClosedWindow.start_A (Finset.Subset.refl _)
  obtain ⟨δ,hd,cap⟩ := Incidence.budget s p full init sub incl q uses
    (Shadow.selects_prepared s r) (ApproxPatch.room_of_required large.le hc.le)

  obtain ⟨inp,count,ep,ht,hk,cover,st,zero⟩ :=
    ClosedWindow.place_table s.periodicSystem.s full s.root_mem r i sub s.identity _
      (lt_min hd (FlatWindows.threshold_pos p.positive))
  obtain ⟨w,hw,ord,_⟩ := Result.conditional105 r inp pos even idx
  let sch := plan r inp
  have b : ∀ z ∈ sch.S, Rooted.Boolean z := fun z hz =>
    (WindowInputs.table_bits (Q:=p.Q) (w:=z) (ht ▸ (show z ∈ inp.table from hz))).1
  have ok : Tests p sch w :=
    ⟨hw,ep.trans_le (min_le_right _ _),ht,hk,st.passed,
      fun z hz => filled_length st sep full (incl.trans sub) (b z hz)⟩
  have view : ∀ z ∈ sch.S, accepts sch z →
      LocalModel.View s.group RealData.q (RealData.b a) a p.Q z :=
    fun z hz h => (zero z (b z hz)).mp h.2.2
  refine ⟨s,p,W,sch,w,select s p sch w sep full gap ok ord
    (fun c => Template.reference s p w c st count cover) room used ?_ view⟩
  intro I Λ _ _ C apart
  apply Incidence.test_count s p C sch q cap (ep.trans_le (min_le_left _ _)) apart
    (incl.trans sub) count
  intro f pass
  have hb := bits ok apart f pass.1
  exact ⟨view _ hb pass.2, (ok.keep _ hb pass.2).trans_ne one_ne_zero⟩

end
end PairLab.Ground
