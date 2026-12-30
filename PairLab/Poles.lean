module

public import PairLab.Characters
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
An abstract pole count for crystallographic rotation groups. The pole
stabilizers are allowed to have orders 2, 3, 4, 6. No list of rotation
groups or geometric classification of the dihedral case is assumed.
-/

namespace PairLab.Poles
open MulAction
open scoped Classical Pointwise
noncomputable section

variable {R P : Type*} [Group R] [MulAction R P]

def Allowed (n : ℕ) : Prop := n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

structure Data (R P : Type*) [Group R] [MulAction R P] : Prop where
  fixed : ∀ g : R, g ≠ 1 → Nat.card (fixedBy P g) = 2
  orders : ∀ x : P, Allowed (Nat.card (stabilizer R x))

def Suitable (n m : ℕ) : Prop :=
  (m = 4 ∨ m = 6) ∧ (m * 2 = n ∨ m * 4 = n)

private def Ratio (n m : ℕ) : Prop :=
  m * 2 = n ∨ m * 3 = n ∨ m * 4 = n ∨ m * 6 = n

private theorem ratio (d : Data R P) (x : P) :
    Ratio (Nat.card R) (Nat.card (orbit R x)) := by
  have e := Nat.card_congr (orbitProdStabilizerEquivGroup R x)
  rw [Nat.card_prod] at e
  have st := d.orders x
  unfold Allowed at st
  unfold Ratio
  rcases st with h | h | h | h <;> rw [h] at e <;> omega

set_option maxHeartbeats 1200000 in
private theorem three_sizes {n x y z : ℕ} (large : 6 < n) (total : x + y + z = n + 2)
    (rx : Ratio n x) (ry : Ratio n y) (rz : Ratio n z) :
    (n = 8 ∨ n = 12 ∨ n = 24) ∧ (Suitable n x ∨ Suitable n y ∨ Suitable n z) := by
  unfold Ratio at *
  unfold Suitable
  omega

abbrev Classes (R P : Type*) [Group R] [MulAction R P] := orbitRel.Quotient R P

variable [Fintype R] [Fintype P]

private theorem burnside (d : Data R P) :
    Nat.card (Classes R P) * Nat.card R + 2 = Nat.card P + 2 * Nat.card R := by
  have eq := sum_card_fixedBy_eq_card_orbits_mul_card_group R P
  have terms (g : R) : Fintype.card (fixedBy P g) + (if g = 1 then 2 else 0) =
      2 + (if g = 1 then Fintype.card P else 0) := by
    by_cases h : g = 1
    · subst g
      simp [Nat.add_comm]
    · have hn : Fintype.card (fixedBy P g) = 2 := by
        rw [← Nat.card_eq_fintype_card, d.fixed g h]
      simp [hn, h]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => terms g)
  simp only [Finset.sum_add_distrib, eq, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at s
  simp at s
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa only [Nat.mul_comm, Nat.add_comm] using s

omit [Fintype R] in
private theorem class_sum :
    (∑ c : Classes R P, Nat.card (orbit R c.out)) = Nat.card P := by
  have h := Fintype.card_congr (selfEquivSigmaOrbits R P)
  rw [Fintype.card_sigma] at h
  simpa only [Nat.card_eq_fintype_card] using h.symm

theorem three_orbits (d : Data R P) (large : 6 < Nat.card R) :
    Nat.card (Classes R P) = 3 := by
  have burn := burnside d
  have upper : 2 * Nat.card P ≤ Nat.card (Classes R P) * Nat.card R := by
    rw [← class_sum (R := R) (P := P), Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Classes R P, Nat.card R := by
        apply Finset.sum_le_sum
        intro c _
        have r := ratio d c.out
        unfold Ratio at r
        omega
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card (α := Classes R P)]
  have lower : 2 * Nat.card (Classes R P) ≤ Nat.card P := by
    rw [← class_sum (R := R) (P := P)]
    calc
      _ = ∑ _ : Classes R P, (2 : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
          Nat.card_eq_fintype_card (α := Classes R P)]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        have r := ratio d c.out
        unfold Ratio at r
        omega
  rcases lt_trichotomy (Nat.card (Classes R P)) 3 with lt | eq | gt
  · have := Nat.mul_le_mul_right (Nat.card R - 2)
      (show Nat.card (Classes R P) ≤ 2 by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at this
    omega
  · exact eq
  · have := Nat.mul_le_mul_right (Nat.card R)
      (show 4 ≤ Nat.card (Classes R P) by omega)
    omega

theorem large_orbit (d : Data R P) (large : 6 < Nat.card R) :
    (Nat.card R = 8 ∨ Nat.card R = 12 ∨ Nat.card R = 24) ∧
      ∃ x : P, Suitable (Nat.card R) (Nat.card (orbit R x)) := by
  have three := three_orbits d large
  have burn := burnside d
  rw [three] at burn
  let e : Fin 3 ≃ Classes R P :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact three)).symm
  let a (i : Fin 3) := (e i).out
  have sum : Nat.card (orbit R (a 0)) + Nat.card (orbit R (a 1)) +
      Nat.card (orbit R (a 2)) = Nat.card R + 2 := by
    have hs := (Equiv.sum_comp e (fun c => Nat.card (orbit R c.out))).trans
      (class_sum (R := R) (P := P))
    rw [Fin.sum_univ_three] at hs
    unfold a
    omega
  obtain ⟨nums, h⟩ := three_sizes large sum (ratio d _) (ratio d _) (ratio d _)
  refine ⟨nums, ?_⟩
  rcases h with h | h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem card_le_24 (d : Data R P) : Nat.card R ≤ 24 := by
  by_cases large : 6 < Nat.card R
  · have := (large_orbit d large).1
    omega
  · omega

omit [Fintype R] in
/-- There is no ambiguity from two orbits with the same order-two
stabilizer size. A two-group acting on an even-sized orbit cannot fix
only one point. In the pole setting the second fixed point is unique. -/
private theorem second_fixed {x : P} (hx : Suitable (Nat.card R) (Nat.card (orbit R x)))
    [Finite R] :
    ∃ y ∈ orbit R x, y ≠ x ∧ ∀ g : R, g • x = x → g • y = y := by
  have pos : 0 < Nat.card (orbit R x) := by rcases hx.1 with h | h <;> omega
  have eq := Nat.card_congr (orbitProdStabilizerEquivGroup R x)
  rw [Nat.card_prod] at eq
  have size : Nat.card (stabilizer R x) = 2 ∨ Nat.card (stabilizer R x) = 4 := by
    rcases hx.2 with h | h
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left pos (eq.trans h.symm))
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left pos (eq.trans h.symm))
  have power : IsPGroup 2 (stabilizer R x) := by
    rcases size with h | h
    · exact IsPGroup.of_card (n := 1) h
    · exact IsPGroup.of_card (n := 2) h
  have even : 2 ∣ Nat.card (orbit R x) := by rcases hx.1 with h | h <;> omega
  let a : orbit R x := ⟨x, mem_orbit_self x⟩
  have fix : a ∈ fixedPoints (stabilizer R x) (orbit R x) := by
    intro g
    exact Subtype.ext g.property
  obtain ⟨y, hy, ne⟩ := power.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (orbit R x) even fix
  exact ⟨y.val, y.property, fun h => ne (Subtype.ext h.symm),
    fun g hg => congrArg Subtype.val (hy (⟨g, hg⟩ : stabilizer R x))⟩

omit [Fintype P] in
private theorem stabilizer_nontrivial (d : Data R P) (x : P) :
    ∃ g : R, g ≠ 1 ∧ g • x = x := by
  have hn := d.orders x
  unfold Allowed at hn
  have nt : Nontrivial (stabilizer R x) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : stabilizer R x)
  exact ⟨g.val, fun h => hg (Subtype.ext h), g.property⟩

omit [Fintype R] in
private theorem fixed_pair (d : Data R P) {x y z : P} (ne : y ≠ x)
    {g : R} (hg : g ≠ 1) (gx : g • x = x) (gy : g • y = y)
    (gz : g • z = z) : z = x ∨ z = y := by
  have sub : ({x, y} : Set P) ⊆ fixedBy P g := by
    intro a ha
    rcases (Set.mem_insert_iff.mp ha) with rfl | h
    · exact gx
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ gy
  have eq : ({x, y} : Set P) = fixedBy P g := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_pair (Ne.symm ne)]
    exact (d.fixed g hg).le
  have mem : z ∈ fixedBy P g := gz
  rw [← eq] at mem
  simpa using mem

private theorem pair_fixed (d : Data R P) {x y : P} (ne : y ≠ x)
    (hy : ∀ g : R, g • x = x → g • y = y) (z : P)
    (hz : ∀ g : R, g • x = x → g • z = z) : z = x ∨ z = y := by
  obtain ⟨g, hg, gx⟩ := stabilizer_nontrivial d x
  exact fixed_pair d ne hg gx (hy g gx) (hz g gx)

/-- Every equivariant fixed-point-free choice of antipodes preserves
the selected orbit. Involutivity need not be assumed here. -/
theorem antipodal_orbit (d : Data R P) (large : 6 < Nat.card R) (opp : P → P)
    (free : ∀ x, opp x ≠ x) (equiv : ∀ (g : R) (x : P), opp (g • x) = g • opp x) :
    ∃ x : P, (Nat.card (orbit R x) = 4 ∨ Nat.card (orbit R x) = 6) ∧
      ∀ y ∈ orbit R x, opp y ∈ orbit R x := by
  obtain ⟨x, hx⟩ := (large_orbit d large).2
  obtain ⟨y, hy, ne, fixed⟩ := second_fixed hx
  have eq : opp x = y := (pair_fixed d ne fixed _ (fun g hg => by
    rw [← equiv, hg])).resolve_left (free x)
  refine ⟨x, hx.1, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [equiv, eq]
  exact mem_orbit_of_mem_orbit _ hy

/-- The action alone supplies the involution on the selected orbit.
Taking the other pole fixed by the stabilizer is equivariant by uniqueness. -/
theorem partners (d : Data R P) {x : P} (hx : Suitable (Nat.card R) (Nat.card (orbit R x))) :
    ∃ a : orbit R x → orbit R x, Function.Involutive a ∧ (∀ y, a y ≠ y) ∧
      ∀ (g : R) (y : orbit R x), a (g • y) = g • a y := by
  have ex (y : orbit R x) : ∃ z : orbit R x, z.val ≠ y.val ∧
      ∀ g : R, g • y.val = y.val → g • z.val = z.val := by
    have he : orbit R y.val = orbit R x := orbit_eq_iff.mpr y.property
    obtain ⟨z, hz, ne, hf⟩ := second_fixed
      (show Suitable (Nat.card R) (Nat.card (orbit R y.val)) by rw [he]; exact hx)
    exact ⟨⟨z, he ▸ hz⟩, ne, hf⟩
  choose a ne fix using ex
  refine ⟨a, ?_, fun y hy => ne y (congrArg Subtype.val hy), ?_⟩
  · intro y
    exact Subtype.ext ((pair_fixed d (ne y) (fix y) (a (a y)).val
      (fun g hg => fix (a y) g (fix y g hg))).resolve_right (ne _))
  · intro g y
    have h (k : R) (hk : k • (g • y).val = (g • y).val) :
        k • (g • a y).val = (g • a y).val := by
      change k • g • y.val = g • y.val at hk
      change k • g • (a y).val = g • (a y).val
      have hy : (g⁻¹ * k * g) • y.val = y.val := by
        rw [mul_smul, mul_smul, hk, inv_smul_smul]
      simpa only [mul_smul, smul_inv_smul] using congrArg (g • ·) (fix y _ hy)
    have hy : (g • a y).val ≠ (g • y).val := fun he => ne y (MulAction.injective g he)
    exact Subtype.ext ((pair_fixed d hy h _ (fix (g • y))).resolve_left (ne _))

section Axes
variable {Y : Type*} [MulAction R Y] [Fintype Y] (a : Y → Y)

def axis (y : Y) : Set Y := {y, a y}

omit [Fintype R] [Fintype Y] in
theorem axis_smul (eq : ∀ (g : R) (y : Y), a (g • y) = g • a y) (g : R) (y : Y) :
    g • axis a y = axis a (g • y) := by
  simp only [axis, Set.smul_set_insert, Set.smul_set_singleton, eq]

omit [Fintype R] in
theorem axis_count (inv : Function.Involutive a) (free : ∀ y, a y ≠ y)
    (eq : ∀ (g : R) (y : Y), a (g • y) = g • a y) (y : Y) :
    2 * Nat.card (orbit R (axis a y)) ≤ Nat.card Y := by
  let Z := orbit R (axis a y)
  have lift (z : Z) : ∃ v, axis a v = z.val := by
    obtain ⟨g, hg⟩ := z.property
    exact ⟨g • y, (axis_smul a eq _ _).symm.trans hg⟩
  choose pick hp using lift
  let f : Bool × Z → Y := fun p => if p.1 then a (pick p.2) else pick p.2
  have trace (p : Bool × Z) : axis a (f p) = p.2.val := by
    unfold f
    split
    · rw [← hp p.2, axis, axis, inv, Set.pair_comm]
    · exact hp p.2
  have inj : Function.Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have he : u = v := Subtype.ext ((trace (i,u)).symm.trans
      ((congrArg (axis a) h).trans (trace (j,v))))
    subst v
    cases i <;> cases j <;> simp [f, free, (free _).symm] at h ⊢
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod, show Nat.card Bool = 2 by simp] at this

omit [Fintype R] in
theorem axis_kernel [IsPretransitive R Y] (inv : Function.Involutive a) (free : ∀ y, a y ≠ y)
    (eq : ∀ (g : R) (y : Y), a (g • y) = g • a y)
    (small : Nat.card Y ≤ 6) (y : Y) :
    ∃ N : Subgroup R, N.Normal ∧ N.index ≤ 6 ∧
      ∀ g ∈ N, ∀ v : Y, g • v ∈ axis a v ∧ (g * g) • v = v := by
  let Z := orbit R (axis a y)
  let φ := MulAction.toPermHom R Z
  have size := axis_count a inv free eq y
  have ht : Nat.card Z ≤ 3 := by unfold Z; omega
  refine ⟨φ.ker, inferInstance, ?_, ?_⟩
  · rw [Subgroup.index_ker]
    have n : Fintype.card Z ≤ 3 := by rwa [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective (fun g : φ.range => g.val)
      Subtype.val_injective).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    exact (Nat.factorial_le n).trans (by decide)
  · intro g hg v
    obtain ⟨k, hk⟩ := exists_smul_eq R y v
    have hv : axis a v ∈ orbit R (axis a y) :=
      ⟨k, (axis_smul a eq k y).trans (congrArg (axis a) hk)⟩
    let z : Z := ⟨_, hv⟩
    have he : g • axis a v = axis a v := congrArg Subtype.val
      (show φ g z = z by rw [MonoidHom.mem_ker.mp hg]; rfl)
    rw [axis_smul a eq] at he
    have mem : g • v ∈ axis a v := by rw [← he]; exact Set.mem_insert _ _
    refine ⟨mem, ?_⟩
    rw [mul_smul]
    rcases (show g • v = v ∨ g • v = a v by simpa [axis] using mem) with h | h
    · rw [h, h]
    · rw [h, ← eq, h, inv]

end Axes

omit [Fintype R] in
/-- Two different unoriented axes suffice: the images of one chosen pole
on each determine a rotation. There are only four such image pairs. -/
private theorem two_axes (d : Data R P) {x : P} (large : 2 < Nat.card (orbit R x))
    (a : orbit R x → orbit R x) (free : ∀ y, a y ≠ y)
    (equiv : ∀ (g : R) (y : orbit R x), a (g • y) = g • a y)
    (N : Subgroup R) (fix : ∀ g ∈ N, ∀ v : orbit R x, g • v ∈ axis a v) :
    Nat.card N ≤ 4 := by
  let y : orbit R x := ⟨x, mem_orbit_self x⟩
  have two (w : orbit R x) : Nat.card (axis a w) = 2 :=
    Set.ncard_pair (Ne.symm (free w))
  have ex : ∃ z, z ∉ axis a y := by
    by_contra! h
    have he := Nat.card_le_card_of_injective (fun z => (⟨z, h z⟩ : axis a y))
      (fun _ _ e => congrArg Subtype.val e)
    rw [two] at he
    omega
  obtain ⟨z, hz⟩ := ex
  let f : N → axis a y × axis a z := fun g =>
    (⟨_, fix _ g.property y⟩, ⟨_, fix _ g.property z⟩)
  have inj : Function.Injective f := by
    intro g h he
    have ey : (h.val⁻¹ * g.val) • y = y := by
      rw [mul_smul, inv_smul_eq_iff]
      exact congrArg (fun b : axis a y × axis a z => b.1.val) he
    have ez : (h.val⁻¹ * g.val) • z = z := by
      rw [mul_smul, inv_smul_eq_iff]
      exact congrArg (fun b : axis a y × axis a z => b.2.val) he
    have ea : (h.val⁻¹ * g.val) • a y = a y := by rw [← equiv, ey]
    by_contra hne
    have ne : h.val⁻¹ * g.val ≠ 1 := fun e => hne (Subtype.ext (inv_mul_eq_one.mp e).symm)
    have diff : (a y).val ≠ y.val := fun e => free y (Subtype.ext e)
    rcases fixed_pair d diff ne (congrArg Subtype.val ey) (congrArg Subtype.val ea)
      (z := z.val) (congrArg Subtype.val ez) with e | e
    · exact hz (Or.inl (Subtype.ext e))
    · exact hz (Or.inr (Subtype.ext e))
  have le := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod, two, two] at le

/-- The kernel on the unoriented axes has index at most six. Its elements
square to the identity since the square fixes at least four poles. -/
theorem elementary (d : Data R P) :
    ∃ N : Subgroup R, N.Normal ∧ N.index ≤ 6 ∧ Nat.card N ≤ 4 ∧ Characters.Elementary N := by
  by_cases small : Nat.card R ≤ 6
  · refine ⟨⊥, inferInstance, by rwa [Subgroup.index_bot], by simp, ?_⟩
    intro n
    exact Subtype.ext (by simp [show n.val = 1 from n.property])
  obtain ⟨x, hx⟩ := (large_orbit d (lt_of_not_ge small)).2
  obtain ⟨a, inv, free, equiv⟩ := partners d hx
  have bound := hx.1
  obtain ⟨N, normal, limit, sq⟩ := axis_kernel a inv free equiv
    (by omega) ⟨x, mem_orbit_self x⟩
  refine ⟨N, normal, limit, two_axes d (x := x) (by omega) a free equiv N
    (fun g hg v => (sq g hg v).1), ?_⟩
  intro g
  apply Subtype.ext
  change g.val * g.val = 1
  by_contra h
  have sub : orbit R x ⊆ fixedBy P (g.val * g.val) := by
    intro y hy
    exact congrArg Subtype.val (sq _ g.property ⟨y, hy⟩).2
  have le := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
  rw [d.fixed _ h] at le
  omega

section Reflections
variable {G : Type*} [Group G] [Fintype G]

/-- A possibly improper symmetry acts by a rotation and a sign. We only
need the sign of a square to equal the identity sign and the pair of
coordinates to be injective. The rotation projection need not be onto. -/
theorem point_group (d : Data R P) (pr : G →* R) (sign : G → Bool)
    (faithful : Function.Injective (fun g => (pr g, sign g)))
    (square : ∀ g, sign (g * g) = sign 1) :
    Fintype.card G ≤ 48 ∧
      ∃ N : Subgroup G, N.Normal ∧ N.index ≤ 6 ∧ Nat.card N ≤ 8 ∧ Characters.Elementary N := by
  constructor
  · have bound := card_le_24 d
    rw [Nat.card_eq_fintype_card] at bound
    have le := Fintype.card_le_of_injective _ faithful
    rw [Fintype.card_prod, Fintype.card_bool] at le
    omega
  obtain ⟨N, normal, limit, four, sq⟩ := elementary d
  refine ⟨N.comap pr, inferInstance, ?_, ?_, ?_⟩
  · rw [Subgroup.index_comap]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero N.index_ne_zero)
      (N.relIndex_dvd_index_of_normal pr.range)).trans limit
  · let f : N.comap pr → N × Bool := fun x => (⟨pr x.val, x.property⟩, sign x.val)
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (faithful (congrArg (fun z : N × Bool => (z.1.val, z.2)) e))
    have h := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod, show Nat.card Bool = 2 by simp] at h
    omega
  intro g
  apply Subtype.ext
  change g.val * g.val = 1
  apply faithful
  apply Prod.ext
  · change pr (g.val * g.val) = pr 1
    rw [map_mul, map_one]
    exact congrArg Subtype.val (sq ⟨pr g.val, g.property⟩)
  · exact square g.val

/-- The pole hypotheses supply both group bounds used by the finite
selector. The eighth-order splitting assumption concerns each candidate
fiber separately. -/
theorem selector48 {I U α : Type*} [Fintype I] [MulAction G I] [Fintype α]
    (d : Data R P) (pr : G →* R) (sign : G → Bool)
    (faithful : Function.Injective (fun g => (pr g, sign g)))
    (square : ∀ g, sign (g * g) = sign 1)
    (x : I → ℝ) (points : α → U → ℝ) (T : Finset α)
    (V : I → Degree.Poly U) (deg : ∀ i, (V i).totalDegree ≤ 4)
    (targets : ∀ i ∈ T, GroupLayers.read V (points i) ∈ Characters.orbit G x)
    (size : ∀ b ∈ Characters.orbit G x, (Characters.orbit G x).card *
      (Splitting.fiberTargets (GroupLayers.read V ∘ points) b T).card ≤ 48)
    (split : ∀ b ∈ Characters.orbit G x, Splitting.Splits (Splitting.polynomials
      (fun i : {i // GroupLayers.read V (points i) = b} => points i.val)) 8) :
    ∃ p : Degree.Poly U, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, MvPolynomial.eval (points i) p = 0) ∧
      ∀ i, i ∉ T → 1 ≤ MvPolynomial.eval (points i) p := by
  obtain ⟨bound, N, normal, hi, _, he⟩ := point_group d pr sign faithful square
  exact Characters.selector48 he hi bound x points T V deg targets size split

end Reflections

end
end PairLab.Poles
