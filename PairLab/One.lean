module

public import PairLab.UpperBound

@[expose] public section

/-! A variable arity ceiling, stability constant and energy minimum.
No fixed numerical cutoff occurs in the definitions. -/
namespace PairLab.One
open Geometry KernelLaw UpperBound Packing Periodize
open scoped Classical ContDiff
noncomputable section

variable {E I Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Admissible (m : ℕ) (K : Kernels E) (R M : ℝ) : Prop where
  nonneg : 0 ≤ R ∧ 0 ≤ M
  smooth : ∀ n, ContDiff ℝ ∞ (K n)
  bound : ∀ n x, |K n x| ≤ M
  symmetric : ∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x
  invariant : ∀ n (g : E ≃ₗᵢ[ℝ] E) t x, K n (fun j => g (x j) + t) = K n x
  range : ∀ n x (i j : Fin n), i ≠ j → R < dist (x i) (x j) → K n x = 0
  order : ∀ n, ¬ (2 ≤ n ∧ n ≤ m) → ∀ x, K n x = 0
  stable : ∃ b : ℝ, 0 ≤ b ∧ ∀ (I : Type) [Fintype I] (x : I → E), Function.Injective x →
    -b * (Fintype.card I : ℝ) ≤ ∑ T ∈ (Finset.univ : Finset I).powerset, value K x T

variable (K : Kernels E) [AddCommGroup Λ] (C : Cell I Λ E)

def Representatives (A : Finset (Support I Λ)) :=
  (∀ T ∈ A, value K C.y T ≠ 0) ∧
  (∀ S, value K C.y S ≠ 0 → ∃! T, T ∈ A ∧ Related S T)

def Energy [Fintype I] (e : ℝ) :=
  (∃ A, Representatives K C A) ∧ ∀ A, Representatives K C A →
    (∑ T ∈ A, value K C.y T) / (Fintype.card I : ℝ) = e

def UniquePhase (X : Set E) (e₀ : ℝ) :=
  ∀ (I Λ : Type) [Fintype I] [Nonempty I] [AddCommGroup Λ] (C : Cell I Λ E),
    Crystal (Set.range C.y) →
    ∃ e : ℝ, Energy K C e ∧ e₀ ≤ e ∧ (e = e₀ ↔ Set.range C.y ∈ Ground.copies X)

def Possible (m : ℕ) (X : Set E) :=
  ∃ (K : Kernels E) (R M e₀ : ℝ), Admissible m K R M ∧ UniquePhase K X e₀

def Universal (m : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (X : Set V),
    Crystal X → Possible m X


theorem reps_iff {R M : ℝ} (reg : Regular K R M) (A : Finset (Support I Λ)) :
    Representatives K C A ↔ Reps K C A := by
  refine ⟨fun h => ⟨?_,h.2⟩, fun h => ⟨fun T ht => (h.1 T ht).2.2,h.2⟩⟩
  intro T ht
  have size : 2 ≤ T.card ∧ T.card ≤ 105 := by
    by_contra bad
    exact h.1 T ht (reg.order T.card bad _)
  exact ⟨size.1,size.2,h.1 T ht⟩

theorem energy_iff [Fintype I] {R M : ℝ} (reg : Regular K R M) (e : ℝ) :
    Energy K C e ↔ Computes K C e := by
  simp only [Energy,Computes,reps_iff K C reg]

theorem upper : Universal 105 := by
  intro V _ _ X h
  obtain ⟨K,R,M,reg,_,st,_,_,sel⟩ := single_phase_105 X h
  refine ⟨K,R,M,-1,⟨⟨reg.range_nonneg,reg.bound_nonneg⟩,
    reg.smooth,reg.bound,reg.symmetric,reg.invariant,reg.range,reg.order,?_⟩,?_⟩
  · refine ⟨1,zero_le_one,?_⟩
    intro I _ x _
    rw [neg_one_mul]
    refine (st I x).trans_eq (Finset.sum_subset (Finset.filter_subset _ _) ?_)
    intro T ht miss
    exact reg.order T.card (fun ha => miss (Finset.mem_filter.mpr ⟨ht,ha⟩)) _
  · intro I Λ _ _ _ C _
    obtain ⟨e,he,hlo,eq⟩ := sel I Λ C
    exact ⟨e,(energy_iff K C reg e).mpr he,hlo,eq⟩

/-- The least uniform arity, with a separate choice of potentials for
each prescribed crystal. -/
def K_one := Nat.find (show ∃ m, Universal m from ⟨105,upper⟩)

theorem least : IsLeast {m | Universal m} K_one :=
  ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem at_most : K_one ≤ 105 := least.2 upper


theorem Possible.mono {m n : ℕ} {X : Set E} (h : Possible m X) (le : m ≤ n) :
    Possible n X := by
  obtain ⟨K,R,M,e,g,u⟩ := h
  exact ⟨K,R,M,e,⟨g.nonneg,g.smooth,g.bound,g.symmetric,g.invariant,g.range,
    fun k hn => g.order k fun h => hn ⟨h.1,h.2.trans le⟩,g.stable⟩,u⟩

theorem universal_iff (m : ℕ) : Universal m ↔ K_one ≤ m :=
  ⟨fun h => least.2 h, fun le V _ _ X h => (least.1 V X h).mono le⟩

omit [InnerProductSpace ℝ E] in
/-- There is no freedom to leave the value of the energy unspecified,
whether the set of nonzero orbits is empty or not. -/
theorem unique [Fintype I] {u v : ℝ} (a : Energy K C u) (b : Energy K C v) : u = v := by
  obtain ⟨A,h⟩ := a.1
  exact (a.2 A h).symm.trans (b.2 A h)

end
end PairLab.One
