module

public import PairLab.Rank
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Field.Rat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Action.Faithful

@[expose] public section

/-!
The low-symmetry orientation seed. Each root in a finite
period cell supplies its set of allowed displacements. The three-point
reading is symmetrized only by simultaneous negation of the two vectors.
-/
namespace PairLab.Orientation
open scoped Classical
noncomputable section

variable {G H R X B I L : Type*} [Group G] [Group H] [AddGroup X]
  [MulAction G X] [Fintype B]

def pair (D : B → Set X) (u : X) : ℚ :=
  ((Finset.univ.filter fun b => u ∈ D b).card : ℚ)

def triple (D : B → Set X) (u w : X) : ℚ :=
  ((Finset.univ.filter fun b => u ∈ D b ∧ w ∈ D b).card : ℚ)

def symTriple (D : B → Set X) (u w : X) : ℚ :=
  triple D u w + triple D (-u) (-w)

def read (D : B → Set X) (a : X) (g : G) : ℚ := pair D (g⁻¹ • a)

def seed (D : B → Set X) (u w : X) (s g : G) : ℚ :=
  symTriple D ((g⁻¹ * s) • u) ((g⁻¹ * s) • w)

def Agree (D : B → Set X) (g k : G) : Prop := ∀ a, read D a g = read D a k

/-- The only symmetries of the pair count act as identity or inversion. -/
def Low (G : Type*) [Group G] [MulAction G X] (D : B → Set X) : Prop :=
  ∀ g : G, (∀ a, pair D (g • a) = pair D a) →
    (∀ a : X, g • a = a) ∨ (∀ a : X, g • a = -a)

theorem seed_congr {D : B → Set X} (low : Low G D) (u w : X) (s : G)
    {g k : G} (h : Agree D g k) : seed D u w s g = seed D u w s k := by
  have hc : ∀ a, pair D ((g⁻¹ * k) • a) = pair D a := by
    intro a
    simpa only [read, mul_smul, inv_smul_smul] using h (k • a)
  have act (a : X) : (g⁻¹ * s) • a = (g⁻¹ * k) • ((k⁻¹ * s) • a) := by
    rw [← mul_smul, mul_assoc, ← mul_assoc k, mul_inv_cancel, one_mul]
  unfold seed
  rw [act u, act w]
  rcases low _ hc with hp | hn
  · rw [hp, hp]
  · rw [hn, hn]
    simp only [symTriple, neg_neg, add_comm]

theorem seed_self {D : B → Set X} {u w : X} (h : ∃ b, u ∈ D b ∧ w ∈ D b) (g : G) :
    seed D u w g g ≠ 0 := by
  obtain ⟨b, hb⟩ := h
  have hp : 0 < (Finset.univ.filter fun b => u ∈ D b ∧ w ∈ D b).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  simp only [seed, inv_mul_cancel, one_smul, symTriple, triple]
  exact ne_of_gt (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hp) (Nat.cast_nonneg _))

def shell (G : Type*) [Group G] [MulAction G X] (D : B → Set X) (a : X) : Set X :=
  {x | (∃ g : G, g • a = x) ∧ ∃ b, x ∈ D b ∨ -x ∈ D b}

def stabilizer (G : Type*) [Group G] [MulAction G X] (u w : X) : Set G :=
  {g | g • u = u ∧ g • w = w}

omit [AddGroup X] in
theorem finite_fiber {u w : X} (hf : (stabilizer G u w).Finite) (p : X × X) :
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

omit [AddGroup X] in
private theorem triple_hit {D : B → Set X} {a b : X} (h : triple D a b ≠ 0) :
    ∃ i, a ∈ D i ∧ b ∈ D i := by
  have hne : (Finset.univ.filter fun i => a ∈ D i ∧ b ∈ D i).card ≠ 0 := by
    intro hz
    exact h (by rw [triple, hz, Nat.cast_zero])
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Local finiteness is needed only on the two selected shells. A single
finite joint stabilizer controls every fiber, including those off the orbit. -/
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
  change symTriple D (k • u) (k • w) ≠ 0 at hg
  by_cases h : triple D (k • u) (k • w) = 0
  · obtain ⟨i, hi, hj⟩ := triple_hit (by simpa only [symTriple, h, zero_add] using hg :
      triple D (-(k • u)) (-(k • w)) ≠ 0)
    exact ⟨_, ⟨⟨k, rfl⟩, i, Or.inr hi⟩, _, ⟨⟨k, rfl⟩, i, Or.inr hj⟩, rfl⟩
  · obtain ⟨i, hi, hj⟩ := triple_hit h
    exact ⟨_, ⟨⟨k, rfl⟩, i, Or.inl hi⟩, _, ⟨⟨k, rfl⟩, i, Or.inl hj⟩, rfl⟩

/-- Representatives for a disjoint union of free H-orbits on the space
of pair tables. No normality of H is required. -/
def rep (ι : H →* G) (b : R → G) (x : R × H) : G := ι x.2 * b x.1

structure Atlas (D : B → Set X) (ι : H →* G) (b : R → G) : Prop where
  cover : ∀ g : G, ∃ x : R × H, Agree D (rep ι b x) g
  unique : ∀ x z : R × H, Agree D (rep ι b x) (rep ι b z) → x = z

def rows (D : B → Set X) (u w : X) (ι : H →* G) (b : R → G) :
    Set (Rank.Row ℚ R H) :=
  {v | ∃ s : G, ∀ j t, (v j).coeff t = seed D u w s (rep ι b (j, t))}

def obs (D : B → Set X) (ι : H →* G) (b : R → G) (a : X) (x : R × H) : ℚ :=
  read D a (rep ι b x)

variable {D : B → Set X} {ι : H →* G} {b : R → G} {u w : X}

private theorem rows_closed (t : H) (v : Rank.Row ℚ R H) (hv : v ∈ rows D u w ι b) :
    Rank.translate t v ∈ rows D u w ι b := by
  obtain ⟨s, hs⟩ := hv
  refine ⟨(ι t)⁻¹ * s, ?_⟩
  intro j h
  simp [Rank.translate, hs, seed, rep, mul_assoc]

private theorem rows_cover (atlas : Atlas D ι b)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hu : (shell G D u).Finite)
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
  simp only [obs, read, rep, map_mul, mul_inv_rev, mul_smul]

omit [AddGroup X] in
private theorem obs_sep (atlas : Atlas D ι b) (x z : R × H) (hne : x ≠ z) :
    ∃ a, obs D ι b a x ≠ obs D ι b a z := by
  by_contra! h
  exact hne (atlas.unique x z h)

/-- A linear combination of translates of the single three-point seed,
each multiplied by at most n two-point readings. -/
def filters (D : B → Set X) (u w : X) (p : I → G) (n : ℕ) : Submodule ℚ (I → ℚ) :=
  Submodule.span ℚ {v | ∃ s : G, ∃ l : List X, l.length ≤ n ∧
    ∀ i, v i = (l.map fun a => read D a (p i)).prod * seed D u w s (p i)}

private theorem realize (low : Low G D) (p : I → G) (q : I → R × H)
    (hp : ∀ i, Agree D (rep ι b (q i)) (p i)) (n : ℕ) :
    Rank.products (rows D u w ι b) (obs D ι b) n ≤
      (filters D u w p n).comap (Rank.table q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, ⟨s, hs⟩, l, hl, rfl⟩
  apply Submodule.subset_span
  refine ⟨s, l, hl, ?_⟩
  intro i
  have hpair (a : X) : obs D ι b a (q i) = read D a (p i) := hp i a
  change (l.map fun a => obs D ι b a (q i)).prod * (v (q i).1).coeff (q i).2 = _
  rw [hs]
  simpa only [hpair] using congrArg ((l.map fun a => read D a (p i)).prod * ·)
    (seed_congr low u w s (hp i))

/-- The list can contain repeated orientations and repeated pair tables. -/
theorem interpolate [DivisionRing L] [Fintype R] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (atlas : Atlas D ι b) (low : Low G D)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) (y : G → ℚ) (hy : ∀ g k, Agree D g k → y g = y k) :
    (fun i => y (p i)) ∈ filters D u w p (Fintype.card R - 1) := by
  choose q hq using fun i => atlas.cover (p i)
  obtain ⟨v, hv, hvq⟩ := Rank.interpolate_products (rows D u w ι b) (obs D ι b)
    e he (fun t a => (ι t)⁻¹ • a) rows_closed (obs_cov D ι b)
    (rows_cover atlas hit hu hw hf) (obs_sep atlas) q (fun x => y (rep ι b x))
  have ht : Rank.table q v = fun i => y (p i) :=
    funext fun i => (hvq i).trans (hy _ _ (hq i))
  rw [← ht]
  exact realize low p q hq _ hv

def selected (D : B → Set X) (g : G) : ℚ := if Agree D g 1 then 1 else 0

theorem orientation_filter [DivisionRing L] [Fintype R] [Fintype I]
    (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (atlas : Atlas D ι b) (low : Low G D)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) :
    (fun i => selected D (p i)) ∈ filters D u w p (Fintype.card R - 1) := by
  refine interpolate e he atlas low hit hu hw hf p (selected D) ?_
  intro g k h
  have eq : Agree D g 1 ↔ Agree D k 1 :=
    ⟨fun h₁ a => (h a).symm.trans (h₁ a), fun h₁ a => (h a).trans (h₁ a)⟩
  simp only [selected, eq]

/-! ## Constructing the free orbits and counting them -/

section Orbits
omit [AddGroup X]

theorem Agree.left {g k : G} (h : Agree D g k) (s : G) : Agree D (s * g) (s * k) := by
  intro a
  simpa only [read, mul_inv_rev, mul_smul] using h (s⁻¹ • a)

def orbitSetoid (D : B → Set X) (ι : H →* G) : Setoid G where
  r g k := ∃ t : H, Agree D (ι t * g) k
  iseqv := by
    constructor
    · exact fun g => ⟨1, by simp [Agree]⟩
    · rintro g k ⟨t, h⟩
      refine ⟨t⁻¹, fun a => ?_⟩
      simpa only [map_inv, inv_mul_cancel_left] using ((h.left (ι t)⁻¹) a).symm
    · rintro g k l ⟨t, h⟩ ⟨s, hs⟩
      refine ⟨s * t, fun a => ?_⟩
      simpa only [map_mul, mul_assoc] using ((h.left (ι s)) a).trans (hs a)

abbrev Orbits (D : B → Set X) (ι : H →* G) := Quotient (orbitSetoid D ι)

theorem atlas_of_free (free : ∀ t g, Agree D (ι t * g) g → t = 1) :
    Atlas D ι (fun r : Orbits D ι => r.out) := by
  constructor
  · intro g
    let r : Orbits D ι := Quotient.mk _ g
    obtain ⟨t, ht⟩ := Quotient.exact (show Quotient.mk _ r.out = Quotient.mk _ g from
      Quotient.out_eq r)
    exact ⟨(r, t), ht⟩
  · rintro ⟨r, t⟩ ⟨z, h⟩ he
    have ha : Agree D (ι (h⁻¹ * t) * r.out) z.out := by
      simpa only [rep, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using he.left (ι h)⁻¹
    have hrel : (orbitSetoid D ι).r r.out z.out := ⟨h⁻¹ * t, ha⟩
    have hr : r = z := (Quotient.out_eq r).symm.trans
      ((Quotient.sound hrel).trans (Quotient.out_eq z))
    subst z
    exact Prod.ext rfl (inv_mul_eq_one.mp (free _ _ ha)).symm

/-- The pair-count stabilizer J, represented by its underlying subtype. -/
abbrev Sym (G : Type*) [Group G] [MulAction G X] (D : B → Set X) :=
  {j : G // Agree D j 1}

variable {K : Type*}

/-- A right-coset label is unchanged by left H-translation. Each H-orbit
of pair tables accounts for exactly |J| distinct right cosets. -/
theorem atlas_index (atlas : Atlas D ι b) (tag : G → K) (onto : Function.Surjective tag)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k) :
    Nonempty ((R × Sym G D) ≃ K) := by
  let f (x : R × Sym G D) := tag (b x.1 * x.2.val)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨r, j⟩ ⟨z, k⟩ h
    obtain ⟨t, ht⟩ := (eqtag (b r * j.val) (b z * k.val)).mp h
    have ha : Agree D (ι t * b r) (b z) := by
      have hj : Agree D (ι t * (b r * j.val)) (ι t * b r) := by
        simpa only [mul_one] using (j.property.left (b r)).left (ι t)
      have hk : Agree D (b z * k.val) (b z) := by simpa only [mul_one] using k.property.left (b z)
      rw [ht] at hj
      exact fun a => (hj a).symm.trans (hk a)
    have he := atlas.unique (r, t) (z, 1) (by simpa only [rep, map_one, one_mul] using ha)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [map_one, one_mul] at ht
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel ht))
  · intro k
    obtain ⟨g, rfl⟩ := onto k
    obtain ⟨⟨r, t⟩, hr⟩ := atlas.cover g
    let j := (ι t * b r)⁻¹ * g
    have hj : Agree D j 1 := by
      intro a
      simpa only [rep, inv_mul_cancel, j] using ((hr.left (ι t * b r)⁻¹) a).symm
    refine ⟨(r, ⟨j, hj⟩), (eqtag _ _).mpr ⟨t, ?_⟩⟩
    change ι t * (b r * ((ι t * b r)⁻¹ * g)) = g
    rw [← mul_assoc, mul_inv_cancel_left]

end Orbits

/-- For the low-symmetry branch, excluding involutions already suffices.
The conjugate fixing the reference pair table has square one. -/
theorem low_free [FaithfulSMul G X] (low : Low G D)
    (noTwo : ∀ t : H, ι t * ι t = 1 → t = 1) (t : H) (g : G)
    (h : Agree D (ι t * g) g) : t = 1 := by
  let z := g⁻¹ * (ι t * g)
  have hz : ∀ a, pair D (z • a) = pair D a := by
    intro a
    rw [show z • a = g⁻¹ • ((ι t * g) • a) from mul_smul _ _ _]
    simpa only [read, inv_smul_smul] using (h ((ι t * g) • a)).symm
  have hs : z * z = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro a
    rw [mul_smul, one_smul]
    rcases low z hz with hp | hn
    · rw [hp, hp]
    · rw [hn, hn, neg_neg]
  apply noTwo
  have he := congrArg (fun k : G => g * k * g⁻¹) hs
  simpa only [z, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, one_mul] using he

/-- The three-point orientation filter with a bound expressed directly
in terms of the index of H. The right-coset labels can come from any
surjective enumeration, and H need not be normal. -/
theorem index_filter {K : Type*} [Fintype K] [DivisionRing L] [Fintype I]
    [FaithfulSMul G X] (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (tag : G → K) (onto : Function.Surjective tag)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k)
    (noTwo : ∀ t : H, ι t * ι t = 1 → t = 1)
    (low : Low G D) (order : Nat.card (Sym G D) = 2)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hu : (shell G D u).Finite)
    (hw : (shell G D w).Finite) (hf : (stabilizer G u w).Finite)
    (p : I → G) :
    (fun i => selected D (p i)) ∈ filters D u w p (Fintype.card K / 2 - 1) := by
  have atlas := atlas_of_free (low_free low noTwo)
  obtain ⟨z⟩ := atlas_index atlas tag onto eqtag
  let j : Sym G D := ⟨1, fun _ => rfl⟩
  let : Fintype (Orbits D ι) := Fintype.ofInjective (fun r : Orbits D ι => z (r, j))
    (fun _ _ h => congrArg Prod.fst (z.injective h))
  have hcard := Nat.card_congr z
  rw [Nat.card_prod, order, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  rw [show Fintype.card K / 2 = Fintype.card (Orbits D ι) by omega]
  exact orientation_filter e he atlas low hit hu hw hf p

end
end PairLab.Orientation
