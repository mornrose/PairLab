module

public import PairLab.Coincidences
public import PairLab.IntrinsicAll
public import PairLab.PrimitiveBasis
public import PairLab.ReduceCell
public import PairLab.MetricInvariance

@[expose] public section

/-! The upper bound, stated directly for a set in a real inner product
space. A witness of periodicity need not generate the full period group. -/
namespace PairLab.UpperBound
open KernelLaw Candidate Geometry Packing FrameMatrix
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Crystal (X : Set E) : Prop where
  occupied : X.Nonempty
  finite : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite
  periods : ∃ L : Module.Basis (Fin 3) ℝ E,
    ∀ r : Geometry.Lattice, ∀ y, y ∈ X ↔ y + L.equivFun.symm (embed r) ∈ X

theorem primitive (X : Set E) (h : Crystal X) :
    ∃ (L : Module.Basis (Fin 3) ℝ E) (B : Type) (_ : Fintype B) (_ : Nonempty B)
      (a : B → Space), TargetCell.Separated a ∧ PairStabilizer.Full (RealData.b a) ∧
      physical L a = X := by
  obtain ⟨L,hL⟩ := h.periods
  obtain ⟨L',full⟩ := PrimitiveBasis.exists_basis X L h.occupied h.finite hL
  exact ⟨L',ReduceCell.reduce X L' h.occupied h.finite full⟩

/-- In particular all the point sets in the target class have a competitor
presentation in the domain of the energy. -/
theorem present (X : Set E) (h : Crystal X) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Cell I Geometry.Lattice E),
      Set.range C.y = X := by
  obtain ⟨L,I,fi,ne,a,sep,_,eq⟩ := primitive X h
  exact ⟨I,fi,ne,TargetCell.cell L a sep,(TargetCell.cell_range sep L).trans eq⟩

def Intrinsic (K : Kernels E) : Prop :=
  ∀ (I Λ J Γ : Type) [Fintype I] [Nonempty I] [AddCommGroup Λ]
    [Fintype J] [Nonempty J] [AddCommGroup Γ] (C : Cell I Λ E) (D : Cell J Γ E),
    Set.range C.y ∈ Ground.copies (Set.range D.y) →
    ∀ e e', Computes K C e → Computes K D e' → e = e'

def StableAll (K : Kernels E) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → E), -(Fintype.card I : ℝ) ≤
    ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105, value K x T

def Attained (K : Kernels E) (X : Set E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Cell I Geometry.Lattice E),
    Set.range C.y = X ∧ Computes K C (-1)

theorem reflexive (X : Set E) : X ∈ Ground.copies X :=
  ⟨LinearIsometryEquiv.refl ℝ E,0,fun y => by simp⟩

theorem attained (X : Set E) (h : Crystal X) (K : Kernels E) (sel : Selects K X) :
    Attained K X := by
  obtain ⟨I,fi,ne,C,eq⟩ := present X h
  obtain ⟨e,hc,_,opt⟩ := sel _ _ C
  have same : Set.range C.y ∈ Ground.copies X := by rw [eq]; exact reflexive X
  exact ⟨I,fi,ne,C,eq, (opt.mpr same) ▸ hc⟩


theorem intrinsic {B W : Type} {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
    {v : Fin 3 → Space} {t : ℤ}
    (p : Template.Plan L a v t) (sch : Certificate.Scheme Space Space W)
    (w : Certificate.Coeff) (c : ℝ) (ord : Verified.Order105 sch w) :
    Intrinsic (kernel p sch w c) := by
  intro I Λ J Γ _ _ _ _ _ _ C D same e e' he he'
  obtain ⟨O,x,h⟩ := same
  have eq := IntrinsicAll.per_particle p C D sch w c O x h
  have hI : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hJ : (Fintype.card J : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold total region at eq
  rw [add_div,add_div,div_self hI,div_self hJ] at eq
  exact (computes_unique _ _ he (computes C p sch w c ord)).trans
    ((add_left_cancel eq).trans (computes_unique _ _ (computes D p sch w c ord) he'))


/-- One set of kernels for the given crystal. The competitor may have
a different density, number of sites, ambient lattice and choice of cell.
The energy is the unordered orbit sum divided by the number of sites,
without adding a one-body baseline. -/
theorem single_phase_105 (X : Set E) (h : Crystal X) :
    ∃ (K : Kernels E) (R M : ℝ), Regular K R M ∧
      (∀ n x y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → K n x = K n y) ∧
      StableAll K ∧ Intrinsic K ∧ Attained K X ∧ Selects K X := by
  obtain ⟨L,B,fi,ne,a,sep,full,rfl⟩ := primitive X h
  obtain ⟨i⟩ := ne
  let _ : Nonempty B := ⟨i⟩
  let _ : Nontrivial E := ⟨0,L 0,(L.ne_zero 0).symm⟩
  obtain ⟨s,p,W,sch,w,c,_,win⟩ := Ground.construct L a i sep full
  obtain ⟨M,reg⟩ := regular p sch w c win.1
  obtain ⟨st,sel⟩ := objective sch w c s p sep full win
  exact ⟨kernel p sch w c,_,M,reg,fun n => MetricInvariance.distances _ (reg.invariant n),
    st.with_coincidences reg.smooth,intrinsic p sch w c win.1,attained _ h _ sel,sel⟩

end
end PairLab.UpperBound
