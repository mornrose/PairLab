module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Bounded interpolation on finitely many free orbits

In the orientation argument the row coordinates are indexed by a finite
type `R` of orbits and each coordinate belongs to the ordinary group algebra.
The only group-theoretic assumption is an injective ring homomorphism from the
group algebra to a division ring. No topology on the group is used.
-/

noncomputable section
namespace PairLab.Rank

open Module

variable {K I A : Type*} [Field K]

section FiniteTable

variable [Fintype I]

private lemma basis_sum [DecidableEq I] (v : I → K) :
    ∑ i, v i • (Pi.single i 1 : I → K) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- In a space stable under separating diagonal multipliers, a nonvanishing
seed at each point suffices to realize all tables. -/
theorem invariant_eq_top (S : Submodule K (I → K)) (f : A → I → K)
    (seed : ∀ i, ∃ v ∈ S, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j)
    (stable : ∀ a, ∀ v ∈ S, f a * v ∈ S) :
    S = ⊤ := by
  classical
  have isolate (i : I) (s : Finset I) :
      ∃ v ∈ S, v i ≠ 0 ∧ ∀ j ∈ s, i ≠ j → v j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv, hi⟩ := seed i
      exact ⟨v, hv, hi, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨v, hv, hi, hz⟩ := ih
      by_cases hij : i = j
      · exact ⟨v, hv, hi, by
          intro k hk hne
          exact hz k ((Finset.mem_insert.mp hk).resolve_left
            (fun hkj => hne (hij.trans hkj.symm))) hne⟩
      obtain ⟨a, ha⟩ := sep i j hij
      refine ⟨f a * v - f a j • v, S.sub_mem (stable a v hv) (S.smul_mem _ hv), ?_, ?_⟩
      · change f a i * v i - f a j * v i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr ha) hi
      · intro k hk hne
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact sub_self _
        · simp [hz k hk hne]
  have e (i : I) : (Pi.single i 1 : I → K) ∈ S := by
    obtain ⟨v, hv, hi, hz⟩ := isolate i Finset.univ
    have heq : (Pi.single i 1 : I → K) = (v i)⁻¹ • v := by
      funext j
      by_cases h : i = j
      · subst j
        simp [hi]
      · simp [Ne.symm h, hz j (Finset.mem_univ _) h]
    rw [heq]
    exact S.smul_mem _ hv
  apply top_unique
  intro v _
  rw [← basis_sum v]
  exact S.sum_mem fun i _ => S.smul_mem _ (e i)

/-- Any positive rank budget of at most `r` gives interpolation at step `r - 1`.
No bound on the cardinality of the table occurs in this step count. -/
theorem bounded_interpolation (V : ℕ → Submodule K (I → K)) (f : A → I → K)
    (ρ : ℕ → ℕ) (r : ℕ)
    (mono : Monotone V)
    (seed : ∀ i, ∃ v ∈ V 0, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j)
    (step : ∀ n a, ∀ v ∈ V n, f a * v ∈ V (n + 1))
    (pos : 0 < ρ 0) (bound : ∀ n, ρ n ≤ r)
    (grow : ∀ n, V n < V (n + 1) → ρ n < ρ (n + 1)) :
    V (r - 1) = ⊤ := by
  by_contra h
  have inc (n : ℕ) (hn : n ≤ r - 1) : ρ n < ρ (n + 1) := by
    apply grow
    refine lt_of_le_of_ne (mono (Nat.le_succ n)) ?_
    intro eq
    have top : V n = ⊤ := by
      refine invariant_eq_top (V n) f ?_ sep ?_
      · intro i
        obtain ⟨v, hv, hi⟩ := seed i
        exact ⟨v, mono (Nat.zero_le n) hv, hi⟩
      · intro a v hv
        rw [eq]
        exact step n a v hv
    exact h (top_unique (top.ge.trans (mono hn)))
  have lower (n : ℕ) (hn : n ≤ r) : n < ρ n := by
    induction n with
    | zero => exact pos
    | succ n ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega)) (inc n (by omega))
  exact (Nat.not_lt_of_le (bound r)) (lower r le_rfl)

end FiniteTable

section Rows

variable {R H L : Type*} [Group H] [DivisionRing L]

/-- Finitely supported functions on a disjoint union of free left H-orbits
when the set of orbits R is finite. -/
abbrev Row (K R H : Type*) [Field K] := R → MonoidAlgebra K H

/-- The finite list of coefficient queries. Repetitions are allowed. -/
def table (p : I → R × H) : Row K R H →ₗ[K] (I → K) where
  toFun v i := (v (p i).1).coeff (p i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left translation by t⁻¹, hence the coefficient at x reads v(t x). -/
def translate (t : H) (v : Row K R H) : Row K R H :=
  fun j => MonoidAlgebra.single t⁻¹ 1 * v j

def Invariant (V : Submodule K (Row K R H)) : Prop :=
  ∀ t : H, ∀ v ∈ V, translate t v ∈ V

variable [Fintype I]

/-- One inverse group element for each query, with the weights on the right. -/
def pairing (p : I → R × H) (b : I → K) (v : Row K R H) : MonoidAlgebra K H :=
  ∑ i, v (p i).1 * MonoidAlgebra.single (p i).2⁻¹ (b i)

/-- The entire coefficient identity is proved in K[H], before taking any
embedding. In particular it does not require a coefficient map on L. -/
theorem pairing_coeff (p : I → R × H) (b : I → K) (v : Row K R H) (t : H) :
    (pairing p b v).coeff t = ∑ i, table p (translate t v) i * b i := by
  change (pairing p b v).coeff t = ∑ i, (translate t v (p i).1).coeff (p i).2 * b i
  simp [pairing, MonoidAlgebra.coeff_sum, translate]

/-- A separating linear functional on the finite table yields an annihilating
column in the group algebra, nonzero on the requested witness. -/
theorem exists_column (p : I → R × H) (V : Submodule K (Row K R H))
    (hV : Invariant V) (w : Row K R H) (hw : table p w ∉ V.map (table p)) :
    ∃ b : I → K, (∀ v ∈ V, pairing p b v = 0) ∧ pairing p b w ≠ 0 := by
  classical
  obtain ⟨φ, hφ, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  let b : I → K := fun i => φ (Pi.single i 1)
  have formula (v : Row K R H) (t : H) :
      (pairing p b v).coeff t = φ (table p (translate t v)) := by
    rw [pairing_coeff]
    have hsum := congrArg φ (basis_sum (table p (translate t v)))
    simpa only [map_sum, map_smul, smul_eq_mul, b] using hsum
  refine ⟨b, ?_, ?_⟩
  · intro v hv
    apply MonoidAlgebra.coeff_eq_zero.mp
    ext t
    rw [formula]
    change φ (table p (translate t v)) = 0
    rw [← Submodule.mem_bot K, ← hzero]
    exact ⟨_, ⟨_, hV t v hv, rfl⟩, rfl⟩
  · intro h
    have h1 := formula w 1
    have ht : translate 1 w = w := by
      funext j
      simp [translate, ← MonoidAlgebra.one_def]
    rw [ht, h] at h1
    exact hφ h1.symm

variable (e : MonoidAlgebra K H →+* L)

def embedRow (v : Row K R H) : R → L := fun j => e (v j)

/-- This is a left span over the possibly noncommutative division ring L. -/
def rowSpan (V : Submodule K (Row K R H)) : Submodule L (R → L) :=
  Submodule.span L (embedRow e '' (V : Set (Row K R H)))

/-- Right multiplication by the column is left L-linear. -/
def column (p : I → R × H) (b : I → K) : (R → L) →ₗ[L] L where
  toFun x := ∑ i, x (p i).1 * e (MonoidAlgebra.single (p i).2⁻¹ (b i))
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem column_embed (p : I → R × H) (b : I → K) (v : Row K R H) :
    column e p b (embedRow e v) = e (pairing p b v) := by
  simp [column, embedRow, pairing, map_sum]

variable [Fintype R]

/-- The strict finite-list rank lemma. Left invariance of the smaller space
alone suffices. No commutation between scalars in the division ring is used. -/
theorem rank_lt_of_table_lt (he : Function.Injective e)
    (p : I → R × H) {V W : Submodule K (Row K R H)}
    (hVW : V ≤ W) (hV : Invariant V) (h : V.map (table p) < W.map (table p)) :
    finrank L (rowSpan e V) < finrank L (rowSpan e W) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hnot⟩ := not_le_iff_exists_mem_notMem.mp h.not_ge
  obtain ⟨b, hzero, hne⟩ := exists_column p V hV w hnot
  have hker : rowSpan e V ≤ LinearMap.ker (column e p b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change column e p b (embedRow e v) = 0
    rw [column_embed, hzero v hv, map_zero]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono hVW)) ?_
  intro hle
  have mem : embedRow e w ∈ rowSpan e W := Submodule.subset_span ⟨w, hw, rfl⟩
  have hz := LinearMap.mem_ker.mp (hker (hle mem))
  rw [column_embed] at hz
  exact hne (he (hz.trans (map_zero e).symm))

/-- A local version on any finite table. Only separation and generation on
the given table are needed. The empty table is included. -/
theorem interpolate_rows (he : Function.Injective e)
    (V : ℕ → Submodule K (Row K R H)) (p : I → R × H) (f : A → I → K)
    (mono : Monotone V) (inv : ∀ n, Invariant (V n))
    (seed : ∀ i, ∃ v ∈ V 0, table p v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j)
    (step : ∀ n a, ∀ v ∈ V n, ∃ w ∈ V (n + 1), table p w = f a * table p v)
    (y : I → K) :
    ∃ v ∈ V (Fintype.card R - 1), table p v = y := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    exact ⟨0, Submodule.zero_mem _, funext fun i => isEmptyElim i⟩
  | inr hi =>
    let T := fun n => (V n).map (table p)
    let ρ := fun n => finrank L (rowSpan e (V n))
    have pos : 0 < ρ 0 := by
      obtain ⟨i⟩ := hi
      obtain ⟨v, hv, hne⟩ := seed i
      have mem : embedRow e v ∈ rowSpan e (V 0) := Submodule.subset_span ⟨v, hv, rfl⟩
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      refine ⟨⟨_, mem⟩, fun hz => hne ?_⟩
      have hval : e (v (p i).1) = 0 := congrFun (congrArg Subtype.val hz) (p i).1
      have hzero : v (p i).1 = 0 := he (hval.trans (map_zero e).symm)
      change (v (p i).1).coeff (p i).2 = 0
      rw [hzero]
      rfl
    have full : T (Fintype.card R - 1) = ⊤ := by
      refine bounded_interpolation T f ρ (Fintype.card R) ?_ ?_ sep ?_ pos ?_ ?_
      · exact fun _ _ h => Submodule.map_mono (mono h)
      · intro i
        obtain ⟨v, hv, hne⟩ := seed i
        exact ⟨table p v, ⟨v, hv, rfl⟩, hne⟩
      · rintro n a _ ⟨v, hv, rfl⟩
        exact step n a v hv
      · intro n
        exact (rowSpan e (V n)).finrank_le.trans_eq (Module.finrank_pi L)
      · intro n hn
        exact rank_lt_of_table_lt e he p (mono (Nat.le_succ n)) (inv n) hn
    have hmem : y ∈ T (Fintype.card R - 1) := by rw [full]; exact Submodule.mem_top
    exact hmem

end Rows

section Products

variable {R H L : Type*} [Group H] [DivisionRing L]

/-- Pointwise multiplication by any function on the free orbits. The
multiplier may have infinite support, the input row bounds the output support. -/
def weight (g : R × H → K) : Row K R H →ₗ[K] Row K R H where
  toFun v j := MonoidAlgebra.ofCoeff (Finsupp.onFinset (v j).coeff.support
    (fun t => g (j, t) * (v j).coeff t) (by
      intro t ht
      exact Finsupp.mem_support_iff.mpr (fun hz => ht (by rw [hz, mul_zero]))))
  map_add' v w := by
    funext j
    apply MonoidAlgebra.coeff_injective
    ext t
    change g (j, t) * ((v j).coeff t + (w j).coeff t) =
      g (j, t) * (v j).coeff t + g (j, t) * (w j).coeff t
    exact mul_add _ _ _
  map_smul' c v := by
    funext j
    apply MonoidAlgebra.coeff_injective
    ext t
    change g (j, t) * (c * (v j).coeff t) = c * (g (j, t) * (v j).coeff t)
    exact mul_left_comm _ _ _

omit [Group H] in
@[simp] theorem weight_coeff (g : R × H → K) (v : Row K R H) (j : R) (t : H) :
    (weight g v j).coeff t = g (j, t) * (v j).coeff t := rfl

private def shift (t : H) : Row K R H →ₗ[K] Row K R H where
  toFun := translate t
  map_add' v w := by funext j; exact mul_add _ _ _
  map_smul' c v := by
    funext j
    apply MonoidAlgebra.coeff_injective
    ext u
    simp only [translate, Pi.smul_apply, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_smul_apply, one_mul, RingHom.id_apply]

omit [Group H] in
private lemma span_maps_to {S T : Set (Row K R H)} (m : Row K R H →ₗ[K] Row K R H)
    (h : Set.MapsTo m S T) : ∀ v ∈ Submodule.span K S, m v ∈ Submodule.span K T := by
  have le : Submodule.span K S ≤ (Submodule.span K T).comap m :=
    Submodule.span_le.mpr (fun _ hv => Submodule.subset_span (h hv))
  exact fun _ hv => le hv

variable (seeds : Set (Row K R H)) (f : A → R × H → K)

/-- A seed multiplied by the observables in a list, allowing repetitions. -/
def word (u : Row K R H) (l : List A) : Row K R H :=
  weight (fun x => (l.map fun a => f a x).prod) u

/-- The actual filtration by number of observables, counting the seed separately. -/
def products (n : ℕ) : Submodule K (Row K R H) :=
  Submodule.span K {v | ∃ u ∈ seeds, ∃ l : List A, l.length ≤ n ∧ word f u l = v}

omit [Group H] in
theorem products_mono : Monotone (products seeds f) := by
  intro n m h
  apply Submodule.span_mono
  rintro v ⟨u, hu, l, hl, heq⟩
  exact ⟨u, hu, l, hl.trans h, heq⟩

omit [Group H] in
theorem seed_mem {u : Row K R H} (hu : u ∈ seeds) : u ∈ products seeds f 0 := by
  apply Submodule.subset_span
  refine ⟨u, hu, [], le_rfl, ?_⟩
  funext j
  apply MonoidAlgebra.coeff_injective
  ext t
  simp [word]

omit [Group H] in
theorem weight_mem (n : ℕ) (a : A) :
    ∀ v ∈ products seeds f n, weight (f a) v ∈ products seeds f (n + 1) := by
  apply span_maps_to
  rintro _ ⟨u, hu, l, hl, rfl⟩
  refine ⟨u, hu, a :: l, Nat.succ_le_succ hl, ?_⟩
  funext j
  apply MonoidAlgebra.coeff_injective
  ext t
  simp [word, mul_assoc]

/-- Closure of the seed family and of the family of observables under
translation implies invariance of the generated spaces. -/
theorem products_invariant (act : H → A → A)
    (closed : ∀ t : H, ∀ u ∈ seeds, translate t u ∈ seeds)
    (cov : ∀ t a j h, f (act t a) (j, h) = f a (j, t * h))
    (n : ℕ) : Invariant (products seeds f n) := by
  intro t
  apply span_maps_to (shift t)
  rintro _ ⟨u, hu, l, hl, rfl⟩
  refine ⟨translate t u, closed t u hu, l.map (act t), by simpa using hl, ?_⟩
  funext j
  apply MonoidAlgebra.coeff_injective
  ext h
  change (word f (translate t u) (l.map (act t)) j).coeff h =
    (translate t (word f u l) j).coeff h
  simp [word, translate, List.map_map, Function.comp_def, cov]

variable [Fintype I] [Fintype R]

/-- Exact interpolation by a linear combination of seeds times at most
`card R - 1` observables. Duplicated queries receive the same value from y. -/
theorem interpolate_products (e : MonoidAlgebra K H →+* L) (he : Function.Injective e)
    (act : H → A → A)
    (closed : ∀ t : H, ∀ u ∈ seeds, translate t u ∈ seeds)
    (cov : ∀ t a j h, f (act t a) (j, h) = f a (j, t * h))
    (seed : ∀ x : R × H, ∃ u ∈ seeds, (u x.1).coeff x.2 ≠ 0)
    (sep : ∀ x z, x ≠ z → ∃ a, f a x ≠ f a z)
    (p : I → R × H) (y : R × H → K) :
    ∃ v ∈ products seeds f (Fintype.card R - 1), ∀ i, table p v i = y (p i) := by
  classical
  let s := Finset.univ.image p
  let q : s → R × H := fun x => x.val
  obtain ⟨v, hv, heq⟩ := interpolate_rows e he (products seeds f) q
    (fun a i => f a (q i)) (products_mono seeds f)
    (products_invariant seeds f act closed cov)
    (by
      intro i
      obtain ⟨u, hu, hne⟩ := seed (q i)
      exact ⟨u, seed_mem seeds f hu, hne⟩)
    (fun i j h => sep (q i) (q j) (fun heq => h (Subtype.ext heq)))
    (by
      intro n a u hu
      exact ⟨weight (f a) u, weight_mem seeds f n a u hu, rfl⟩)
    (fun i => y (q i))
  refine ⟨v, hv, fun i => ?_⟩
  exact congrFun heq ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

end Products

end PairLab.Rank
