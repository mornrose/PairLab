module

public import PairLab.Evaluation
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Uniform finite-body kernels by Möbius inversion on particle labels.
Coordinates are never deduplicated: two labels may occupy the same point.
Unordered supports are subsets of labels, and changing the ambient label
type preserves each coefficient by the reindexing law for the energy. -/

namespace PairLab.SmoothAssembly
open scoped Classical ContDiff
noncomputable section

variable {I J : Type} {E : Type*}

/-- Boolean-lattice Möbius coefficient of a table, before any order bound. -/
def coefficient (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card - T.card) * f T

theorem coefficient_congr {f g : Finset I → ℝ} {S : Finset I}
    (h : ∀ T ⊆ S, f T = g T) : coefficient f S = coefficient g S :=
  Finset.sum_congr rfl fun T hT => by rw [h T (Finset.mem_powerset.mp hT)]

theorem coefficient_insert (f : Finset I → ℝ) {a : I} {S : Finset I} (ha : a ∉ S) :
    coefficient f (insert a S) = coefficient (fun T => f (insert a T) - f T) S := by
  rw [coefficient, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, coefficient]
  apply Finset.sum_congr rfl
  intro T hT
  have sub := Finset.mem_powerset.mp hT
  have ht : a ∉ T := fun h => ha (sub h)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem ht,
    Nat.add_sub_add_right, show S.card + 1 - T.card = S.card - T.card + 1 by
      have := Finset.card_le_card sub
      omega, pow_succ]
  ring

/-- Any subset-sum representation has exactly these coefficients. -/
theorem inversion (c : Finset I → ℝ) (S : Finset I) :
    coefficient (fun T => ∑ U ∈ T.powerset, c U) S = c S := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp [coefficient]
  | @insert i S hi ih =>
    rw [coefficient_insert _ hi]
    refine Eq.trans (coefficient_congr ?_) (ih (fun T => c (insert i T)))
    intro T hT
    rw [Finset.sum_powerset_insert (show i ∉ T from fun h => hi (hT h)), add_sub_cancel_left]

/-- Conversely, every table is the sum of its coefficients. -/
theorem recover (f : Finset I → ℝ) (S : Finset I) :
    (∑ T ∈ S.powerset, coefficient f T) = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [coefficient]
  | @insert i S hi ih =>
    rw [Finset.sum_powerset_insert hi, ih]
    have step : (∑ T ∈ S.powerset, coefficient f (insert i T)) =
        f (insert i S) - f S := by
      refine Eq.trans ?_ (ih (fun T => f (insert i T) - f T))
      exact Finset.sum_congr rfl fun T hT => coefficient_insert f
        (fun h => hi (Finset.mem_powerset.mp hT h))
    rw [step, add_sub_cancel]

theorem coefficient_map (e : I ↪ J) (f : Finset J → ℝ) (S : Finset I) :
    coefficient (fun T => f (T.map e)) S = coefficient f (S.map e) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [coefficient]
  | @insert i S hi ih =>
    have hn : e i ∉ S.map e := by simpa using hi
    rw [coefficient_insert _ hi, Finset.map_insert, coefficient_insert _ hn,
      ← ih (fun T => f (insert (e i) T) - f T)]
    simp only [Finset.map_insert]

/-- Exact form of the order conclusion in Evaluation.assembled. -/
def Order105 (f : Finset I → ℝ) : Prop :=
  ∃ c : Finset I → ℝ, ∀ S,
    f S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T

theorem identify {f c : Finset I → ℝ}
    (h : ∀ S, f S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T)
    (T : Finset I) :
    coefficient f T = if 2 ≤ T.card ∧ T.card ≤ 105 then c T else 0 := by
  let C := fun A : Finset I => if 2 ≤ A.card ∧ A.card ≤ 105 then c A else 0
  have eq : f = fun S => ∑ U ∈ S.powerset, C U := by
    funext S
    rw [h, Finset.sum_filter]
  rw [eq, inversion]

theorem vanish_order {f : Finset I → ℝ} (h : Order105 f) {T : Finset I}
    (bad : ¬ (2 ≤ T.card ∧ T.card ≤ 105)) : coefficient f T = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [identify hc, ite_eq_right bad]

theorem recover_order {f : Finset I → ℝ} (h : Order105 f) (S : Finset I) :
    f S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, coefficient f T := by
  obtain ⟨c, hc⟩ := h
  rw [hc]
  exact Finset.sum_congr rfl fun T ht => by
    rw [identify hc, ite_eq_left (Finset.mem_filter.mp ht).2]

/-- A zero mixed difference for a single pair kills the entire coefficient. -/
theorem vanish_pair (f : Finset I → ℝ) {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (mixed : ∀ T ⊆ S, i ∉ T → j ∉ T →
      f (insert i (insert j T)) - f (insert j T) - (f (insert i T) - f T) = 0) :
    coefficient f S = 0 := by
  let U := (S.erase i).erase j
  have jmem : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne, hj⟩
  have eq : insert j U = S.erase i := Finset.insert_erase jmem
  have eq' : insert i (insert j U) = S := by rw [eq, Finset.insert_erase hi]
  rw [← eq', coefficient_insert _ (by rw [eq]; simp),
    coefficient_insert _ (show j ∉ U by simp [U])]
  apply Finset.sum_eq_zero
  intro T hT
  have sub := Finset.mem_powerset.mp hT
  have avoid (k : I) (hk : k ∈ T) := Finset.mem_erase.mp (sub hk)
  dsimp only
  rw [mixed T (fun k hk => (Finset.mem_erase.mp (avoid k hk).2).2)
    (fun h => (Finset.mem_erase.mp (avoid i h).2).1 rfl)
    (fun h => (avoid j h).1 rfl), mul_zero]

/-- Same total energy after simultaneously reindexing all positions.
This is the coherence needed to compare restrictions of different tables. -/
structure Family (E : Type*) where
  value : ∀ (I : Type) [Fintype I], (I → E) → ℝ
  reindex : ∀ {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (x : J → E),
    value I (x ∘ e) = value J x

namespace Family
variable (F : Family E)

def restrict (x : I → E) (S : Finset I) : ℝ := F.value S (fun i => x i.val)

def kernel (I : Type) [Fintype I] (x : I → E) : ℝ :=
  coefficient (F.restrict x) Finset.univ

theorem restrict_univ [Fintype I] (x : I → E) :
    F.restrict x Finset.univ = F.value I x := by
  let e : (Finset.univ : Finset I) ≃ I :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  exact F.reindex e x

theorem restrict_map (x : J → E) (e : I ↪ J) (S : Finset I) :
    F.restrict (x ∘ e) S = F.restrict x (S.map e) :=
  F.reindex (Finset.equivMap e S) (fun i => x i.val)

theorem coefficient_embedding [Fintype I] (x : J → E) (e : I ↪ J) :
    F.kernel I (x ∘ e) = coefficient (F.restrict x) (Finset.univ.map e) := by
  rw [kernel, ← coefficient_map]
  exact coefficient_congr fun T _ => F.restrict_map x e T

/-- The coefficient of T equals the same kernel used on T alone.
No positions outside T enter this expression. -/
theorem local_coefficient (x : I → E) (T : Finset I) :
    coefficient (F.restrict x) T = F.kernel T (fun j => x j.val) := by
  have h := F.coefficient_embedding x (Function.Embedding.subtype (fun i => i ∈ T))
  have he : (Finset.univ : Finset T).map (Function.Embedding.subtype _) = T :=
    Finset.attach_map_val
  rw [he] at h
  exact h.symm

theorem reindex_kernel [Fintype I] [Fintype J] (e : I ≃ J) (x : J → E) :
    F.kernel I (x ∘ e) = F.kernel J x := by
  have h := F.coefficient_embedding x e.toEmbedding
  rw [Finset.map_univ_equiv] at h
  exact h

theorem independent (x y : I → E) (T : Finset I) (agree : ∀ i ∈ T, x i = y i) :
    coefficient (F.restrict x) T = coefficient (F.restrict y) T := by
  rw [local_coefficient, local_coefficient]
  exact congrArg _ (funext fun i => agree i.val i.property)

theorem unique (x : I → E) {c : Finset I → ℝ}
    (order : ∀ S, F.restrict x S =
      ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T)
    (T : Finset I) :
    F.kernel T (fun j => x j.val) = if 2 ≤ T.card ∧ T.card ≤ 105 then c T else 0 :=
  (F.local_coefficient x T).symm.trans (identify order T)

theorem reconstruct (x : I → E) (order : Order105 (F.restrict x)) (S : Finset I) :
    F.restrict x S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105,
      F.kernel T (fun i => x i.val) := by
  rw [recover_order order S]
  exact Finset.sum_congr rfl fun T _ => F.local_coefficient x T

theorem total [Fintype I] (x : I → E) (order : Order105 (F.restrict x)) :
    F.value I x = ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
      F.kernel T (fun i => x i.val) :=
  (F.restrict_univ x).symm.trans (F.reconstruct x order Finset.univ)

theorem outside_order [Fintype I] (x : I → E) (order : Order105 (F.restrict x))
    (bad : ¬ (2 ≤ Fintype.card I ∧ Fintype.card I ≤ 105)) :
    F.kernel I x = 0 :=
  vanish_order order (by simpa using bad)

def Invariant (g : E → E) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → E), F.value I (g ∘ x) = F.value I x

theorem kernel_invariant [Fintype I] (g : E → E) (h : F.Invariant g) (x : I → E) :
    F.kernel I (g ∘ x) = F.kernel I x :=
  coefficient_congr (fun T _ => h T (fun i => x i.val))

end Family

/-- Link the local order assumption to the fixed frame and crowding
expansion. The equation must hold for every restriction of the same table. -/
theorem order_of_assembled {U A B K : Type} {D : ℕ}
    (s : Certificate.Scheme U A B) (w : Certificate.Coeff)
    (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ Degree.selectorCost s.h)
    (frames : Finset K) (data : K → Evaluation.Frame I U) (roots : Finset I)
    (near : I → Finset I) (θ : I → I → ℝ) (pressure : ℝ)
    {f : Finset I → ℝ}
    (eq : ∀ S, f S = (∑ j ∈ frames, (data j).value s w S) +
      pressure * (∑ i ∈ roots, Degree.crowd i (near i) (θ i) S)) : Order105 f := by
  rw [funext eq]
  exact Evaluation.assembled s w hh he hi ho hp frames data roots near θ pressure

namespace Family

/-- Finite arity tables give a coherent family when invariant under
permutations. The result does not depend on the chosen enumerations. -/
def ofArities (F : ∀ n : ℕ, (Fin n → E) → ℝ)
    (perm : ∀ n (σ : Equiv.Perm (Fin n)) x, F n (x ∘ σ) = F n x) : Family E where
  value I _ x := F (Fintype.card I) (x ∘ (Fintype.equivFin I).symm)
  reindex := by
    intro I J _ _ e x
    have rel {m n : ℕ} (a : Fin m ≃ Fin n) (y : Fin n → E) : F m (y ∘ a) = F n y := by
      have eq : m = n := by simpa using Fintype.card_congr a
      subst n
      exact perm _ a _
    let a := (Fintype.equivFin I).symm.trans (e.trans (Fintype.equivFin J))
    simpa only [a, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply]
      using rel a (x ∘ (Fintype.equivFin J).symm)

theorem ofArities_fin (F : ∀ n : ℕ, (Fin n → E) → ℝ)
    (perm : ∀ n (σ : Equiv.Perm (Fin n)) x, F n (x ∘ σ) = F n x)
    (n : ℕ) (x : Fin n → E) : (ofArities F perm).value (Fin n) x = F n x := by
  have rel {m : ℕ} (a : Fin m ≃ Fin n) : F m (x ∘ a) = F n x := by
    have eq : m = n := by simpa using Fintype.card_congr a
    subst m
    exact perm _ a _
  exact rel (Fintype.equivFin (Fin n)).symm

variable (F : Family E)

def arity (n : ℕ) := F.kernel (Fin n)

theorem arity_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    F.arity n (x ∘ σ) = F.arity n x := F.reindex_kernel σ x

theorem arity_on (x : I → E) (T : Finset I) (e : Fin T.card ≃ T) :
    F.arity T.card (fun i => x (e i).val) = coefficient (F.restrict x) T := by
  rw [local_coefficient]
  exact F.reindex_kernel e (fun j => x j.val)

/-- One universal kernel for each arity reconstructs every finite table.
Each cluster is evaluated on its own labels without any outside parameters. -/
theorem arity_total [Fintype I] (x : I → E) (order : Order105 (F.restrict x)) :
    F.value I x = ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
      F.arity T.card (fun j => x (T.equivFin.symm j).val) := by
  rw [← restrict_univ, recover_order order]
  exact Finset.sum_congr rfl fun T _ => (F.arity_on x T T.equivFin.symm).symm

section Analytic

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth : Prop := ∀ (I : Type) [Fintype I], ContDiff ℝ ∞ (F.value I)

def Translation : Prop := ∀ t : E, F.Invariant (fun x => x + t)

def Orthogonal : Prop := ∀ g : E ≃ₗᵢ[ℝ] E, F.Invariant g

def Local (R : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → E) (i j : I), i ≠ j → R < dist (x i) (x j) →
    ∀ T : Finset I, i ∉ T → j ∉ T →
      F.restrict x (insert i (insert j T)) - F.restrict x (insert j T) -
        (F.restrict x (insert i T) - F.restrict x T) = 0

theorem kernel_smooth (smooth : F.Smooth) (I : Type) [Fintype I] :
    ContDiff ℝ ∞ (F.kernel I) := by
  unfold kernel coefficient
  apply ContDiff.sum
  intro T _
  apply ContDiff.mul contDiff_const
  have h : ContDiff ℝ ∞ (fun x : I → E => fun i : T => x i.val) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.val
  exact (smooth T).comp h

theorem arity_isometry (shift : F.Translation) (orth : F.Orthogonal)
    {n : ℕ} (g : E ≃ₗᵢ[ℝ] E) (t : E) (x : Fin n → E) :
    F.arity n (fun i => g (x i) + t) = F.arity n x :=
  (F.kernel_invariant _ (shift t) (g ∘ x)).trans (F.kernel_invariant g (orth g) x)

omit [NormedSpace ℝ E] in
theorem kernel_range {R : ℝ} (locality : F.Local R) [Fintype I] (x : I → E)
    (i j : I) (ne : i ≠ j) (far : R < dist (x i) (x j)) : F.kernel I x = 0 :=
  vanish_pair (F.restrict x) (Finset.mem_univ i) (Finset.mem_univ j) ne
    (fun T _ => locality I x i j ne far T)

variable [FiniteDimensional ℝ E]

theorem kernel_bound {R : ℝ} (smooth : F.Smooth) (shift : F.Translation)
    (locality : F.Local R) (I : Type) [Fintype I] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |F.kernel I x| ≤ C := by
  let r := max R 0
  have pos : 0 ≤ r := le_max_right _ _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : I → E) r).bddAbove_image
    (F.kernel_smooth smooth I).continuous.abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hn : Nonempty I
  · obtain ⟨j⟩ := hn
    by_cases small : ∀ i, dist (x i) (x j) ≤ r
    · have mem : (fun i => x i + -x j) ∈ Metric.closedBall (0 : I → E) r := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg pos]
        intro i
        simpa only [sub_eq_add_neg, dist_eq_norm] using small i
      rw [← F.kernel_invariant _ (shift (-x j)) x]
      exact (hC ⟨_, mem, rfl⟩).trans (le_max_left _ _)
    · obtain ⟨i, hi⟩ := not_forall.mp small
      have ne : i ≠ j := by rintro rfl; rw [dist_self] at hi; contradiction
      rw [F.kernel_range locality x i j ne ((le_max_left R 0).trans_lt (lt_of_not_ge hi)),
        abs_zero]
      exact le_max_right _ _
  · have : IsEmpty I := not_nonempty_iff.mp hn
    have mem : x ∈ Metric.closedBall (0 : I → E) r := by
      rw [Subsingleton.elim x 0, Metric.mem_closedBall, dist_self]
      exact pos
    exact (hC ⟨x, mem, rfl⟩).trans (le_max_left _ _)

end Analytic
end Family

namespace Family

def HasOrder (F : Family E) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → E), Order105 (F.restrict x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ofArities_smooth (f : ∀ n : ℕ, (Fin n → E) → ℝ)
    (perm : ∀ n (σ : Equiv.Perm (Fin n)) x, f n (x ∘ σ) = f n x)
    (smooth : ∀ n, ContDiff ℝ ∞ (f n)) : (ofArities f perm).Smooth := by
  intro I _
  have h : ContDiff ℝ ∞ (fun x : I → E => x ∘ (Fintype.equivFin I).symm) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ _ _
  exact (smooth _).comp h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ofArities_invariant (f : ∀ n : ℕ, (Fin n → E) → ℝ)
    (perm : ∀ n (σ : Equiv.Perm (Fin n)) x, f n (x ∘ σ) = f n x)
    (g : E → E) (inv : ∀ n x, f n (g ∘ x) = f n x) :
    (ofArities f perm).Invariant g :=
  fun I _ x => inv _ (x ∘ (Fintype.equivFin I).symm)

variable [FiniteDimensional ℝ E] (F : Family E)

/-- A single bound suffices across all retained arities. Outside them
the kernel vanishes by uniqueness, with no estimate needed. -/
theorem uniform_bound {R : ℝ} (order : F.HasOrder) (smooth : F.Smooth)
    (shift : F.Translation) (locality : F.Local R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, |F.arity n x| ≤ C := by
  choose c positive bound using fun n : ℕ => F.kernel_bound smooth shift locality (Fin n)
  refine ⟨∑ n ∈ Finset.range 106, c n, Finset.sum_nonneg fun n _ => positive n, ?_⟩
  intro n x
  by_cases small : n ≤ 105
  · exact (bound n x).trans (Finset.single_le_sum (f := c) (fun n _ => positive n)
      (Finset.mem_range.mpr (by omega)))
  · rw [arity, F.outside_order x (order _ x) (by simp [small]), abs_zero]
    exact Finset.sum_nonneg fun n _ => positive n

/-- One family of smooth bounded kernels for all label sets and all
subsets. The range is shared across orders. The sum is unordered, so
no factorial is introduced in either direction. -/
theorem assemble {R : ℝ} (order : F.HasOrder) (smooth : F.Smooth)
    (shift : F.Translation) (orth : F.Orthogonal) (locality : F.Local R) :
    ∃ (K : ∀ n : ℕ, (Fin n → E) → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (K n)) ∧ (∀ n x, |K n x| ≤ C) ∧
      (∀ n (σ : Equiv.Perm (Fin n)) x, K n (x ∘ σ) = K n x) ∧
      (∀ n (g : E ≃ₗᵢ[ℝ] E) t x, K n (fun i => g (x i) + t) = K n x) ∧
      (∀ n x (i j : Fin n), i ≠ j → R < dist (x i) (x j) → K n x = 0) ∧
      (∀ n, ¬ (2 ≤ n ∧ n ≤ 105) → ∀ x, K n x = 0) ∧
      (∀ (I : Type) [Fintype I] (x : I → E) (S : Finset I),
        F.restrict x S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105,
          K T.card (fun j => x (T.equivFin.symm j).val)) ∧
      ∀ (I : Type) [Fintype I] (x : I → E),
        F.value I x = ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
          K T.card (fun j => x (T.equivFin.symm j).val) := by
  obtain ⟨C, pos, bound⟩ := F.uniform_bound order smooth shift locality
  refine ⟨F.arity, C, pos, fun n => F.kernel_smooth smooth (Fin n), bound,
    fun _ => F.arity_perm, fun _ => F.arity_isometry shift orth,
    fun _ x i j => F.kernel_range locality x i j,
    fun n hn x => F.outside_order x (order _ x) (by simpa using hn),
    ?_, fun I _ x => F.arity_total x (order I x)⟩
  intro I _ x S
  rw [recover_order (order I x) S]
  exact Finset.sum_congr rfl fun T _ => (F.arity_on x T T.equivFin.symm).symm

end Family

end
end PairLab.SmoothAssembly
