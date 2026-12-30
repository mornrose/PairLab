module

public import PairLab.Ground
public import PairLab.Intrinsic
public import PairLab.FiniteStability

@[expose] public section

/-! Unordered interactions and energy per particle. A choice of orbit
representatives is allowed to use arbitrary translates, without a
restriction on the locations of their roots. -/

namespace PairLab.KernelLaw
open Geometry Packing Periodize FrameMatrix Candidate Certificate PhysicalLaw
open scoped Classical ContDiff
noncomputable section
variable {E I Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Kernels (E : Type) := ∀ n : ℕ, (Fin n → E) → ℝ

structure Regular (K : Kernels E) (R M : ℝ) : Prop where
  range_nonneg : 0 ≤ R
  bound_nonneg : 0 ≤ M
  smooth : ∀ n, ContDiff ℝ ∞ (K n)
  bound : ∀ n x, |K n x| ≤ M
  symmetric : ∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x
  invariant : ∀ n (g : E ≃ₗᵢ[ℝ] E) t x, K n (fun j => g (x j) + t) = K n x
  range : ∀ n x (i j : Fin n), i ≠ j → R < dist (x i) (x j) → K n x = 0
  order : ∀ n, ¬ (2 ≤ n ∧ n ≤ 105) → ∀ x, K n x = 0

variable (K : Kernels E)

/-- One evaluation per unordered support, using any fixed ordering. -/
def value (x : I → E) (T : Finset I) :=
  K T.card (fun j => x (T.equivFin.symm j).val)

def Stable : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → E), Function.Injective x →
    -(Fintype.card I : ℝ) ≤
    ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105, value K x T

variable [AddCommGroup Λ] (C : Cell I Λ E)

/-- Exactly one representative for each orbit with nonzero energy. -/
def Reps (A : Finset (Support I Λ)) :=
  (∀ T ∈ A, 2 ≤ T.card ∧ T.card ≤ 105 ∧ value K C.y T ≠ 0) ∧
  (∀ S, value K C.y S ≠ 0 → ∃! T, T ∈ A ∧ Related S T)

variable [Fintype I]

def Computes (e : ℝ) :=
  (∃ A, Reps K C A) ∧ ∀ A, Reps K C A →
    (∑ T ∈ A, value K C.y T) / (Fintype.card I : ℝ) = e

omit [InnerProductSpace ℝ E] in
theorem computes_unique {e e' : ℝ} (h : Computes K C e) (h' : Computes K C e') : e = e' := by
  obtain ⟨A,ha⟩ := h.1
  exact (h.2 A ha).symm.trans (h'.2 A ha)

/-- Every nonempty cell has a well-defined energy. The minimizers
are characterized as actual real point sets. -/
def Selects (X : Set E) :=
  ∀ (I Λ : Type) [Fintype I] [Nonempty I] [AddCommGroup Λ] (C : Cell I Λ E),
    ∃ e : ℝ, Computes K C e ∧ -1 ≤ e ∧ (e = -1 ↔ Set.range C.y ∈ Ground.copies X)


variable {W B : Type} {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
    {v : Fin 3 → Space} {t : ℤ}
    (p : Template.Plan L a v t) (sch : Scheme Space Space W) (w : Coeff) (c : ℝ)

def kernel : Kernels E := (p.params.law sch w c).family.arity

theorem regular (ord : Verified.Order105 sch w) :
    ∃ M : ℝ, Regular (kernel p sch w c) (2 * p.params.reach) M := by
  let _ : FiniteDimensional ℝ E := Module.Finite.of_basis L
  let d := p.params
  let D := d.law sch w c
  have order : D.family.HasOrder := fun _ _ x => D.order x ord
  have smooth := D.total_smooth (d.regular sch w c)
  have shift := d.translation sch w c
  have loc := Params.local_energy sch w c p.sound
  obtain ⟨M, pos, bound⟩ := D.family.uniform_bound order smooth shift loc
  exact ⟨M,mul_nonneg (by norm_num) (Params.reach_nonneg p.sound),pos,
    fun n => D.family.kernel_smooth smooth (Fin n),bound,
    fun _ => D.family.arity_perm, fun _ => D.family.arity_isometry shift (d.orthogonal sch w c),
    fun _ x i j => D.family.kernel_range loc x i j,
    fun n hn x => D.family.outside_order x (order _ x) (by simpa using hn)⟩

omit [InnerProductSpace ℝ E] [Fintype I] in
theorem represents {F : SmoothAssembly.Family E} {A : Finset (Support I Λ)}
    (h : Reps F.arity C A) : Representatives (F.restrict C.y) A := by
  constructor
  · intro S hS T hT eq
    have ne := (h.1 S hS).2.2
    exact (h.2 S ne).unique ⟨hS,0,translate_zero _⟩ ⟨hT,key_iff.mp eq⟩
  · intro S hS
    rw [← interaction_eq] at hS
    exact (h.2 S hS).exists


theorem computes [Nonempty I] (ord : Verified.Order105 sch w) :
    Computes (kernel p sch w c) C
      ((∑ i, OrbitLaw.fee (p.params.law sch w c) C.y (i,0)
        (C.ball p.params.reach i)) / (Fintype.card I : ℝ)) := by
  let _ : IsAddTorsionFree Λ := DenseLaw.torsion_free C
  let d := p.params
  let D := d.law sch w c
  obtain ⟨A,_,nz,once,_⟩ := OrbitLaw.physical sch w c p.sound ord C
  refine ⟨⟨A,nz,once⟩,?_⟩
  intro R hr
  have cover : ∀ i z, dist (C.y z) (C.y (i,0)) ≤ d.reach → z ∈ C.ball d.reach i :=
    fun i z h => (C.mem_ball ..).mpr (by rw [← point_dist]; exact h)
  have eq := sum_interactions D.family C.y (OrbitLaw.decomp D C.y)
    (OrbitLaw.cov D C.y C.shift (OrbitLaw.site_move C)
      (OrbitLaw.physical_preserves sch w c d))
    (OrbitLaw.loc D (OrbitLaw.physical_radius sch w c p.sound) C.y (C.ball d.reach) cover)
    (represents C (F:=D.family) hr)
  refine congrArg (· / (Fintype.card I : ℝ)) (eq.trans (Finset.sum_congr rfl ?_))
  intro i _
  exact OrbitLaw.e_eq D C.y _ (cover i _ (by rw [dist_self]; exact Params.reach_nonneg p.sound))


variable [Fintype B] [Nonempty B] {i : B}

theorem objective (s : FiveSystem.Setup L a i) (p : Template.Plan L a s.u s.t)
    (sep : TargetCell.Separated a) (full : PairStabilizer.Full (RealData.b a))
    (win : Ground.Wins s p sch w c sep) :
    Stable (kernel p sch w c) ∧ Selects (kernel p sch w c) (physical L a) := by
  obtain ⟨ord,zero,win⟩ := win
  refine ⟨FiniteStability.arity_lower p sch w c ord (fun I Λ _ _ _ C => (win I Λ C).1),?_⟩
  intro J Γ _ hJ _ Y
  refine ⟨_,computes Y p sch w c ord,?_⟩
  obtain ⟨le,imp⟩ := win J Γ Y
  have pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have eq : total p Y sch w c = 0 ↔ cloud Y ∈ Ground.copies (physical L a) :=
    ⟨imp hJ,fun h => Intrinsic.total_zero p Y sch w c sep full h zero⟩
  unfold total region at eq le
  rw [le_div_iff₀ pos, div_eq_iff pos.ne', neg_one_mul]
  refine ⟨by linarith only [le], Iff.trans ?_ eq⟩
  constructor <;> intro h <;> linarith only [h]

end
end PairLab.KernelLaw
