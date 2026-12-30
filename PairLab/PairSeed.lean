module

public import PairLab.Synthesis
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! High-symmetry orientation selection from pair counts alone. The two
directions in the seed need not occur at the same root. Only the joint
stabilizer and their individual shells must be finite. -/

namespace PairLab.PairSeed
open Orientation MvPolynomial
open scoped Classical
noncomputable section

variable {G H R X B I L : Type*} [Group G] [Group H] [AddGroup X]
  [MulAction G X] [Fintype B]

def seed (D : B → Set X) (u w : X) (s g : G) : ℚ :=
  read D (s • u) g * read D (s • w) g

omit [AddGroup X] in
theorem pair_ne_zero_iff {D : B → Set X} {a : X} :
    pair D a ≠ 0 ↔ ∃ i, a ∈ D i := by
  simp [pair]

omit [AddGroup X] in
theorem seed_self {D : B → Set X} {u w : X}
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (g : G) : seed D u w g g ≠ 0 := by
  simp only [seed, Orientation.read, inv_smul_smul]
  exact mul_ne_zero (pair_ne_zero_iff.mpr hit.1) (pair_ne_zero_iff.mpr hit.2)

omit [AddGroup X] in
private theorem finite_fiber {u w : X} (hf : (stabilizer G u w).Finite) (p : X × X) :
    ((fun g : G => (g • u, g • w)) ⁻¹' {p}).Finite := by
  let S := (fun g : G => (g • u, g • w)) ⁻¹' {p}
  rcases S.eq_empty_or_nonempty with h | ⟨g, hg⟩
  · change S.Finite
    rw [h]
    exact Set.finite_empty
  apply (hf.image (fun k => g * k)).subset
  intro k hk
  have he : (k • u, k • w) = (g • u, g • w) :=
    (show (k • u, k • w) = p from hk).trans (show (g • u, g • w) = p from hg).symm
  obtain ⟨hu, hw⟩ := Prod.mk.inj he
  exact ⟨g⁻¹ * k, ⟨by rw [mul_smul, hu, inv_smul_smul],
    by rw [mul_smul, hw, inv_smul_smul]⟩, mul_inv_cancel_left g k⟩

theorem seed_finite {D : B → Set X} {u w : X} (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite) (s : G) :
    (Function.support (seed D u w s)).Finite := by
  have hp := (hu.image2 Prod.mk hw).preimage' (f := fun g : G => (g • u, g • w))
    (fun p _ => finite_fiber hf p)
  have inj : Function.Injective (fun g : G => g⁻¹ * s) :=
    fun _ _ h => inv_injective (mul_right_cancel h)
  apply (hp.preimage inj.injOn).subset
  intro g hg
  let k := g⁻¹ * s
  have prod : pair D (k • u) * pair D (k • w) ≠ 0 := by
    simpa only [k, mul_smul, seed, Orientation.read] using (show seed D u w s g ≠ 0 from hg)
  obtain ⟨i, hi⟩ := pair_ne_zero_iff.mp (left_ne_zero_of_mul prod)
  obtain ⟨j, hj⟩ := pair_ne_zero_iff.mp (right_ne_zero_of_mul prod)
  exact ⟨_, ⟨⟨k, rfl⟩, i, Or.inl hi⟩, _, ⟨⟨k, rfl⟩, j, Or.inl hj⟩, rfl⟩

def rows (D : B → Set X) (u w : X) (ι : H →* G) (b : R → G) :
    Set (Rank.Row ℚ R H) :=
  {v | ∃ s : G, ∀ j t, (v j).coeff t = seed D u w s (rep ι b (j, t))}

variable {D : B → Set X} {ι : H →* G} {b : R → G} {u w : X}

omit [AddGroup X] in
private theorem rows_closed (t : H) (v : Rank.Row ℚ R H) (hv : v ∈ rows D u w ι b) :
    Rank.translate t v ∈ rows D u w ι b := by
  obtain ⟨s, hs⟩ := hv
  refine ⟨(ι t)⁻¹ * s, ?_⟩
  intro j h
  simp [Rank.translate, hs, seed, rep, Orientation.read, mul_smul]

private theorem rows_cover (atlas : Atlas D ι b)
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite) (x : R × H) :
    ∃ v ∈ rows D u w ι b, (v x.1).coeff x.2 ≠ 0 := by
  let s := rep ι b x
  have finite (j : R) :
      (Function.support (fun t : H => seed D u w s (rep ι b (j, t)))).Finite := by
    have hj : Function.Injective (fun t : H => rep ι b (j, t)) := by
      intro t h he
      exact congrArg Prod.snd (atlas.unique (j, t) (j, h) (fun a => congrArg (read D a) he))
    exact (seed_finite hu hw hf s).preimage hj.injOn
  let v : Rank.Row ℚ R H := fun j =>
    MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (finite j))
  exact ⟨v, ⟨s, fun _ _ => rfl⟩, seed_self hit s⟩

omit [AddGroup X] in
private theorem obs_cov (D : B → Set X) (ι : H →* G) (b : R → G)
    (t : H) (a : X) (j : R) (h : H) :
    obs D ι b ((ι t)⁻¹ • a) (j, h) = obs D ι b a (j, t * h) := by
  simp only [obs, Orientation.read, rep, map_mul, mul_inv_rev, mul_smul]

omit [AddGroup X] in
private theorem obs_sep (atlas : Atlas D ι b) (x z : R × H) (hne : x ≠ z) :
    ∃ a, obs D ι b a x ≠ obs D ι b a z := by
  by_contra! h
  exact hne (atlas.unique x z h)

abbrev Word (X : Type*) (n : ℕ) := {l : List X // l.length ≤ n}

def reading (D : B → Set X) (p : I → G) {n : ℕ} (l : Word X n) (i : I) : ℚ :=
  (l.val.map fun a => read D a (p i)).prod

/-- Every factor is a pair count. The length bound includes both seed factors. -/
def filters (D : B → Set X) (p : I → G) (n : ℕ) : Submodule ℚ (I → ℚ) :=
  Submodule.span ℚ (Set.range (reading D p (n := n)))

omit [AddGroup X] in
private theorem realize (p : I → G) (q : I → R × H)
    (hp : ∀ i, Agree D (rep ι b (q i)) (p i)) (n : ℕ) :
    Rank.products (rows D u w ι b) (obs D ι b) n ≤
      (filters D p (n + 2)).comap (Rank.table q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, ⟨s, hs⟩, l, hl, rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨l ++ [s • u, s • w], by simpa using hl⟩, ?_⟩
  funext i
  have ha (a : X) : obs D ι b a (q i) = read D a (p i) := hp i a
  change ((l ++ [s • u, s • w]).map fun a => read D a (p i)).prod =
    (l.map fun a => obs D ι b a (q i)).prod * (v (q i).1).coeff (q i).2
  rw [hs]
  simp only [ha, seed, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact congrArg (_ * ·) (congrArg₂ (· * ·) (hp i (s • u)).symm (hp i (s • w)).symm)

/-- The list can contain repeated orientations and repeated pair tables. -/
theorem interpolate [DivisionRing L] [Fintype R] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (atlas : Atlas D ι b)
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) (y : G → ℚ) (hy : ∀ g k, Agree D g k → y g = y k) :
    (fun i => y (p i)) ∈ filters D p (1 + Fintype.card R) := by
  choose q hq using fun i => atlas.cover (p i)
  obtain ⟨v, hv, hvq⟩ := Rank.interpolate_products (rows D u w ι b) (obs D ι b)
    e he (fun t a => (ι t)⁻¹ • a) rows_closed (obs_cov D ι b)
    (rows_cover atlas hit hu hw hf) (obs_sep atlas) q (fun x => y (rep ι b x))
  have ht : Rank.table q v = fun i => y (p i) :=
    funext fun i => (hvq i).trans (hy _ _ (hq i))
  rw [← ht]
  obtain ⟨⟨j, _⟩, _⟩ := atlas.cover (1 : G)
  have pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [show 1 + Fintype.card R = (Fintype.card R - 1) + 2 by omega]
  exact realize p q hq _ hv

theorem orientation_filter [DivisionRing L] [Fintype R] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (atlas : Atlas D ι b)
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) :
    (fun i => selected D (p i)) ∈ filters D p (1 + Fintype.card R) := by
  refine interpolate e he atlas hit hu hw hf p (selected D) ?_
  intro g k h
  have eq : Agree D g 1 ↔ Agree D k 1 :=
    ⟨fun h₁ a => (h a).symm.trans (h₁ a), fun h₁ a => (h a).trans (h₁ a)⟩
  simp only [selected, eq]

omit [AddGroup X] in
theorem free_of_disjoint
    (disjoint : ∀ (t : H) (g : G), Agree D (g⁻¹ * ι t * g) 1 → t = 1)
    (t : H) (g : G) (h : Agree D (ι t * g) g) : t = 1 := by
  apply disjoint t g
  simpa only [mul_assoc, inv_mul_cancel] using h.left g⁻¹

omit [AddGroup X] in
/-- Finite pair symmetry and torsion-freeness suffice for the conjugate
intersection hypothesis. No normal subgroup or faithful action is needed. -/
theorem disjoint_of_no_torsion (finite : Nat.card (Sym G D) ≠ 0)
    (noPow : ∀ t : H, ∀ n : ℕ, 0 < n → (ι t)^n = 1 → t = 1)
    (t : H) (g : G) (h : Agree D (g⁻¹ * ι t * g) 1) : t = 1 := by
  have : Finite (Sym G D) := Nat.finite_of_card_ne_zero finite
  let z := g⁻¹ * ι t * g
  have powers (n : ℕ) : Agree D (z ^ n) 1 := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ => rfl
    | succ n ih =>
      rw [pow_succ]
      have ha : Agree D (z ^ n * z) (z ^ n) := by simpa only [mul_one] using h.left (z ^ n)
      exact fun a => (ha a).trans (ih a)
  obtain ⟨m, n, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨z ^ i, powers i⟩ : Sym G D))
  have equal : z ^ m = z ^ n := congrArg Subtype.val he
  have ordered (i j : ℕ) (lt : i < j) (eq : z ^ i = z ^ j) : t = 1 := by
    have hz : z ^ (j - i) = 1 := by
      apply mul_right_cancel (b := z ^ i)
      rw [← pow_add, Nat.sub_add_cancel lt.le, one_mul, eq]
    have conj (k : ℕ) : z ^ k = g⁻¹ * (ι t) ^ k * g := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [z, mul_assoc, mul_inv_cancel_left]
    apply noPow t (j - i) (Nat.sub_pos_of_lt lt)
    rw [conj] at hz
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
      congrArg (fun v => g * v * g⁻¹) hz
  exact (lt_or_gt_of_ne ne).elim (fun h => ordered m n h equal)
    (fun h => ordered n m h equal.symm)

/-- The index counts right cosets of H, with one free H-orbit per
|Sym| cosets. The stabilizer condition only concerns conjugates of Sym. -/
theorem index_filter {K : Type*} [Fintype K] [DivisionRing L] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (tag : G → K) (onto : Function.Surjective tag)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k)
    (disjoint : ∀ (t : H) (g : G), Agree D (g⁻¹ * ι t * g) 1 → t = 1)
    {h : ℕ} (pos : 0 < h) (order : Nat.card (Sym G D) = h)
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) :
    (fun i => selected D (p i)) ∈ filters D p (1 + Fintype.card K / h) := by
  have atlas := atlas_of_free (free_of_disjoint disjoint)
  obtain ⟨z⟩ := atlas_index atlas tag onto eqtag
  let j : Sym G D := ⟨1, fun _ => rfl⟩
  let : Fintype (Orbits D ι) := Fintype.ofInjective (fun r : Orbits D ι => z (r, j))
    (fun _ _ h => congrArg Prod.fst (z.injective h))
  have hcard := Nat.card_congr z
  rw [Nat.card_prod, order, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  rw [← hcard, Nat.mul_div_cancel _ pos]
  exact orientation_filter e he atlas hit hu hw hf p

/-! Synthesis on a finite set of queried displacements. In each pair-only
word take up to two of the readings as the degree-four seed, leaving at
most r - 1 pair readings as multipliers. -/

section Synthesis
omit [AddGroup X]

variable {r h : ℕ}

def synthesize (q : X → Degree.Poly X) (ref : X → ℝ)
    (c : Word X (1 + r) →₀ ℚ) : Degree.Orientation X X (Word X (1 + r)) where
  rows := c.support
  coeff l := c l
  seed l := ((l.val.take 2).map q).prod
  word l := l.val.drop 2
  pair := q
  base := ref
  ball := c.support.biUnion fun l => l.val.toFinset

private theorem list_degree (q : X → Degree.Poly X) (hq : ∀ j, (q j).totalDegree ≤ 2)
    (l : List X) : (l.map q).prod.totalDegree ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact (totalDegree_mul _ _).trans (by have := hq j; omega)

theorem synthesize_valid (hh : 4 ≤ h) (q : X → Degree.Poly X) (ref : X → ℝ)
    (c : Word X (1 + r) →₀ ℚ) (hq : ∀ j, (q j).totalDegree ≤ 2) :
    (synthesize q ref c).Valid h r := by
  refine ⟨hq, ?_, ?_⟩
  · intro l _
    apply (list_degree q hq (l.val.take 2)).trans
    rw [List.length_take, Degree.seedCost, ite_eq_right (show h ≠ 2 by omega)]
    omega
  · intro l _
    change (l.val.drop 2).length ≤ r - 1
    rw [List.length_drop]
    have := l.property
    omega

theorem synthesized_poly (q : X → Degree.Poly X) (ref : X → ℝ)
    (c : Word X (1 + r) →₀ ℚ) :
    (synthesize q ref c).poly q =
      ∑ l ∈ c.support, C (c l : ℝ) * (l.val.map q).prod := by
  simp only [synthesize, Degree.Orientation.poly, ← List.prod_append, ← List.map_append,
    List.take_append_drop]

theorem evaluate (q : X → Degree.Poly X) (ref : X → ℝ) (c : Word X (1 + r) →₀ ℚ)
    (p : I → G) (i : I) (v : X → ℝ)
    (hv : ∀ j ∈ (synthesize q ref c).ball, eval v (q j) = (read D j (p i) : ℝ)) :
    eval v ((synthesize q ref c).poly q) =
      ((c.sum fun l a => a • reading D p l) i : ℚ) := by
  rw [synthesized_poly]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    map_list_prod, eval_C, reading]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  simp only [List.map_map, Function.comp_def]
  have he : (l.val.map fun j => eval v (q j)) = l.val.map fun j => (read D j (p i) : ℝ) := by
    apply List.map_congr_left
    intro j hj
    exact hv j (Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hj⟩)
  rw [he]

theorem materialize {p : I → G} {Y : I → ℚ} (span : Y ∈ filters D p (1 + r))
    (hh : 4 ≤ h) (q : X → Degree.Poly X) (hq : ∀ j, (q j).totalDegree ≤ 2) :
    ∃ o : Degree.Orientation X X (Word X (1 + r)),
      o.Valid h r ∧ (∀ j, o.pair j = q j) ∧ (∀ j, o.base j = (pair D j : ℝ)) ∧
      (∀ l ∈ o.rows, ∀ j ∈ o.word l, j ∈ o.ball) ∧
      ∀ i (v : X → ℝ), (∀ j ∈ o.ball, eval v (q j) = (read D j (p i) : ℝ)) →
        eval v (o.poly o.pair) = (Y i : ℝ) := by
  rw [filters, Finsupp.mem_span_range_iff_exists_finsupp] at span
  obtain ⟨c, hc⟩ := span
  let ref := fun j => (pair D j : ℝ)
  refine ⟨synthesize q ref c, synthesize_valid hh q ref c hq, fun _ => rfl, fun _ => rfl,
    ?_, fun i v hv => (evaluate q ref c p i v hv).trans (by rw [hc])⟩
  intro l hl j hj
  exact Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr (List.mem_of_mem_drop hj)⟩

end Synthesis

/-- Include the identity in the interpolation table. Thus agreement with
the reference pair counts on the finite query set forces the filter to
be one, even when the input view list did not contain the identity. -/
theorem index_synthesis {K : Type*} [Fintype K] [DivisionRing L] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (tag : G → K) (onto : Function.Surjective tag)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k)
    (disjoint : ∀ (t : H) (g : G), Agree D (g⁻¹ * ι t * g) 1 → t = 1)
    {h : ℕ} (hh : 4 ≤ h) (order : Nat.card (Sym G D) = h) (idx : Fintype.card K ≤ 48)
    (hit : (∃ i, u ∈ D i) ∧ ∃ i, w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) (q : X → Degree.Poly X) (hq : ∀ j, (q j).totalDegree ≤ 2) :
    ∃ o : Degree.Orientation X X (Word X (1 + Fintype.card K / h)),
      o.Valid h (Fintype.card K / h) ∧ (∀ j, o.pair j = q j) ∧
      (∀ j, o.base j = (pair D j : ℝ)) ∧ (∀ l ∈ o.rows, ∀ j ∈ o.word l, j ∈ o.ball) ∧
      (o.poly o.pair).totalDegree ≤ 26 ∧ o.frozen h = 1 ∧
      (∀ i (v : X → ℝ), (∀ j ∈ o.ball, eval v (q j) = (read D j (p i) : ℝ)) →
        eval v (o.poly o.pair) = (selected D (p i) : ℝ)) ∧
      ∀ v : X → ℝ, (∀ j ∈ o.ball, eval v (o.pair j) = o.base j) →
        eval v (o.poly o.pair) = 1 := by
  let views : Option I → G := fun i => i.elim 1 p
  have span := index_filter e he tag onto eqtag disjoint (by omega : 0 < h) order
    hit hu hw hf views
  obtain ⟨o, valid, pq, base, words, hv⟩ := materialize span hh q hq
  have hn : h ≠ 2 := by omega
  refine ⟨o, valid, pq, base, words, (o.orient_le valid).trans ?_,
    by simp [Degree.Orientation.frozen, hn], fun i => hv (some i), ?_⟩
  · have bound : Fintype.card K / h ≤ 12 :=
      (Nat.div_le_div_right idx).trans (Nat.div_le_div_left hh (by decide : 0 < 4))
    rw [Degree.orientCost, Degree.seedCost, ite_eq_right hn]
    omega
  · intro v hbase
    have href : ∀ j ∈ o.ball, eval v (q j) = (read D j (views none) : ℝ) := by
      intro j hj
      simpa [pq, base, Orientation.read, views] using hbase j hj
    have good : Agree D (views none) 1 := fun _ => rfl
    rw [hv none v href, selected, ite_eq_left good, Rat.cast_one]

end
end PairLab.PairSeed
