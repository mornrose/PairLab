module

public import PairLab.Candidate
public import PairLab.RealData
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section

/-!
The complete translation group of a locally finite nonempty crystal
is a lattice whenever the supplied periods already span physical space.
-/
namespace PairLab.PrimitiveBasis
open Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E]

def translations (X : Set E) : AddSubgroup E where
  carrier := {v | ∀ y, y ∈ X ↔ y + v ∈ X}
  zero_mem' := fun y => by simp
  add_mem' := by
    intro v w hv hw y
    rw [← add_assoc]
    exact (hv y).trans (hw (y + v))
  neg_mem' := by
    intro v hv y
    simpa using (hv (y + -v)).symm

/-- Evaluation at one occupied point embeds each bounded part of the
translation group into a finite part of the crystal. -/
theorem discrete (X : Set E) (hne : X.Nonempty)
    (fin : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite) :
    DiscreteTopology (translations X).toIntSubmodule := by
  obtain ⟨a, ha⟩ := hne
  let M := (translations X).toIntSubmodule
  let f : M → E := fun v => a + (v : E)
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (add_left_cancel he)
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let S : Set M := {y | dist y x ≤ 1}
  have hS : S.Finite := by
    apply ((fin (f x) 1).preimage inj.injOn).subset
    intro y hy
    have hp : ∀ u, u ∈ X ↔ u + (y : E) ∈ X := y.property
    refine ⟨(hp a).mp ha, ?_⟩
    change dist (a + (y : E)) (a + (x : E)) ≤ 1
    rw [dist_add_left]
    exact hy
  have eq : ({x} : Set M) = Metric.ball x 1 ∩ (S \ {x})ᶜ := by
    ext y
    constructor
    · intro hy
      change y = x at hy
      subst y
      simp
    · rintro ⟨hy, hn⟩
      by_contra h
      exact hn ⟨(Metric.mem_ball.mp hy).le, h⟩
  rw [eq]
  exact Metric.isOpen_ball.inter hS.sdiff.isClosed.isOpen_compl

variable [InnerProductSpace ℝ E]

theorem mem_lattice (L : Module.Basis (Fin 3) ℝ E) (x : E) :
    x ∈ AxisOrders.lattice L ↔ ∃ u : Lattice, L.equivFun.symm (embed u) = x := by
  have h := (RealData.lattice L (L.equivFun x)).symm.trans (RealData.ker _)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h]
  exact exists_congr fun _ => L.equivFun.symm_apply_eq.symm

theorem exists_basis (X : Set E) (L : Module.Basis (Fin 3) ℝ E)
    (hne : X.Nonempty) (fin : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite)
    (periods : ∀ r : Lattice, ∀ y, y ∈ X ↔ y + L.equivFun.symm (embed r) ∈ X) :
    ∃ L' : Module.Basis (Fin 3) ℝ E, ∀ x : E,
      (∀ y, y ∈ X ↔ y + x ∈ X) ↔ ∃ u : Lattice, L'.equivFun.symm (embed u) = x := by
  classical
  let M := (translations X).toIntSubmodule
  let : FiniteDimensional ℝ E := Module.Finite.of_basis L
  let : DiscreteTopology M := discrete X hne fin
  have sub : AxisOrders.lattice L ≤ M := by
    intro x hx
    obtain ⟨u, rfl⟩ := (mem_lattice L x).mp hx
    exact periods u
  let : IsZLattice ℝ M := ⟨by
    apply top_unique
    rw [← L.span_eq]
    exact Submodule.span_mono fun _ h => sub (Submodule.subset_span h)⟩
  let b : Module.Basis (Fin 3) ℤ M :=
    (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ,
          Module.finrank_eq_card_basis L]))
  refine ⟨b.ofZLatticeBasis ℝ, fun x => ?_⟩
  rw [← mem_lattice, AxisOrders.lattice, b.ofZLatticeBasis_span ℝ]
  rfl

theorem of_cell {I : Type} [Fintype I] [Nonempty I]
    (C : Packing.Cell I Lattice E) (L : Module.Basis (Fin 3) ℝ E)
    (h : C.shift = Packing.Cell.period L) :
    ∃ L' : Module.Basis (Fin 3) ℝ E, ∀ x : E,
      (∀ y, y ∈ Set.range C.y ↔ y + x ∈ Set.range C.y) ↔
      ∃ u : Lattice, L'.equivFun.symm (embed u) = x := by
  refine exists_basis (Set.range C.y) L (Set.range_nonempty _) (Candidate.finite C) ?_
  intro r y
  change y ∈ Set.range C.y ↔ y + Packing.Cell.period L r ∈ Set.range C.y
  rw [← h]
  constructor
  · rintro ⟨⟨i, u⟩, rfl⟩
    exact ⟨(i, u + r), by simp [Packing.Cell.y, add_assoc]⟩
  · rintro ⟨⟨i, u⟩, he⟩
    refine ⟨(i, u - r), ?_⟩
    change C.site i + C.shift u = y + C.shift r at he
    simp only [Packing.Cell.y, map_sub, ← add_sub_assoc, he, add_sub_cancel_right]

end
end PairLab.PrimitiveBasis
