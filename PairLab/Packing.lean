module

public import PairLab.Crowding
public import PairLab.CommonRead
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
Packing and near-neighbor repulsion for a periodic configuration. A physical
label consists of a cell index and a lattice translation. The cover of the
interaction ball is chosen before the configuration and its periods.
-/
namespace PairLab.Packing
open Crowding Geometry
open scoped Classical ContDiff
noncomputable section

variable {E I Λ : Type} [NormedAddCommGroup E] [AddCommGroup Λ] {B ρ : ℝ}

structure Boxes (E : Type) [NormedAddCommGroup E] (B ρ : ℝ) where
  centers : Finset E
  tile : E → centers
  diameter : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → tile x = tile y → ‖y - x‖ < ρ

theorem boxes_exist (E : Type) [NormedAddCommGroup E] [ProperSpace E]
    (B : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Boxes E B ρ) := by
  obtain ⟨S, _, hs, cover⟩ := (isCompact_closedBall (0 : E) B).finite_cover_balls
    (show 0 < ρ / 2 by linarith)
  let T := insert (0 : E) hs.toFinset
  have pick (x : E) : ∃ t : T, ‖x‖ ≤ B → dist x t.val < ρ / 2 := by
    by_cases hx : ‖x‖ ≤ B
    · have h := cover (show x ∈ Metric.closedBall (0 : E) B by simpa using hx)
      obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp h
      exact ⟨⟨y, Finset.mem_insert_of_mem (hs.mem_toFinset.mpr hy)⟩, fun _ => he⟩
    · exact ⟨⟨0, Finset.mem_insert_self ..⟩, fun h => (hx h).elim⟩
  choose tile ht using pick
  refine ⟨⟨T, tile, ?_⟩⟩
  intro x y hx hy h
  have hx' := ht x hx
  rw [h, dist_comm] at hx'
  rw [← dist_eq_norm]
  exact (dist_triangle y (tile y).val x).trans_lt (by linarith only [hx', ht y hy])

def boxes (E : Type) [NormedAddCommGroup E] [ProperSpace E] (B : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : Boxes E B ρ := (boxes_exist E B hρ).some

/-- The input is squared distance. -/
def window (ρ d : ℝ) : ℝ := Real.smoothTransition ((4 * ρ ^ 2 - d) / (3 * ρ ^ 2))

theorem window_smooth (ρ : ℝ) : ContDiff ℝ ∞ (window ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem window_nonneg (ρ d : ℝ) : 0 ≤ window ρ d := Real.smoothTransition.nonneg _
theorem window_le_one (ρ d : ℝ) : window ρ d ≤ 1 := Real.smoothTransition.le_one _

theorem flat (hρ : 0 < ρ) {d : ℝ} (h : d ≤ ρ ^ 2) : window ρ d = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))

theorem outside (hρ : 0 < ρ) {d : ℝ} (h : 4 * ρ ^ 2 ≤ d) : window ρ d = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))

structure Cell (I Λ E : Type) [AddCommGroup Λ] [NormedAddCommGroup E] where
  site : I → E
  shift : Λ →+ E
  finite : ∀ R : ℝ, {u : Λ | ‖shift u‖ ≤ R}.Finite
  distinct : Function.Injective (fun z : I × Λ => site z.1 + shift z.2)

namespace Cell

section Basis
variable [NormedSpace ℝ E] (L : Module.Basis (Fin 3) ℝ E)

def period : Lattice →+ E where
  toFun r := L.equivFun.symm (embed r)
  map_zero' := by rw [show embed 0 = 0 from by funext i; simp [embed], map_zero]
  map_add' r s := by rw [CommonRead.embed_add, map_add]

theorem period_injective : Function.Injective (period L) :=
  L.equivFun.symm.injective.comp CommonRead.embed_injective

theorem period_finite (R : ℝ) : {u : Lattice | ‖period L u‖ ≤ R}.Finite := by
  let f := L.equivFunL.toContinuousLinearMap
  obtain ⟨n, hn⟩ := exists_int_gt (‖f‖ * R)
  have box : {u : Lattice | ∀ i, u i ∈ Set.Icc (-n) n}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin 3 => Set.Icc (-n) n) fun _ => Set.finite_Icc _ _
  apply box.subset
  intro u hu i
  have he : f (period L u) = embed u := L.equivFun.apply_symm_apply _
  have bound : |(u i : ℝ)| ≤ n := by
    change ‖embed u i‖ ≤ (n : ℝ)
    rw [← he]
    exact (norm_le_pi_norm _ i).trans ((f.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans hn.le))
  exact_mod_cast abs_le.mp bound

/-- An arbitrary full-rank period basis and representatives distinct
modulo its integer span determine the physical cell. -/
def ofBasis (a : I → E) (sep : ∀ i j r, a i - a j = period L r → i = j) :
    Cell I Lattice E where
  site := a
  shift := period L
  finite := period_finite L
  distinct := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    change a i + period L u = a j + period L v at h
    have eq : i = j := sep i j (v - u) (by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm (a j)])
    subst j
    exact Prod.ext rfl (period_injective L (add_left_cancel h))

end Basis

variable (C : Cell I Λ E)

def y (z : I × Λ) := C.site z.1 + C.shift z.2
def disp (i j : I) (u : Λ) := C.y (j, u) - C.site i

theorem recenter (i j k : I) (u v : Λ) :
    C.disp j k (v - u) = C.disp i k v - C.disp i j u := by
  simp only [disp, y, map_sub]
  abel

theorem reverse (i j : I) (u : Λ) : C.disp j i (-u) = -C.disp i j u := by
  simp only [disp, y, map_neg]
  abel

@[simp] theorem self_disp (i : I) : C.disp i i 0 = 0 := by simp [disp, y]

theorem finite_offsets (i j : I) (R : ℝ) : {u | ‖C.disp i j u‖ ≤ R}.Finite := by
  apply (C.finite (R + ‖C.site i - C.site j‖)).subset
  intro u hu
  have eq : C.shift u = C.disp i j u + (C.site i - C.site j) := by
    simp only [disp, y]
    abel
  change ‖C.shift u‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add_left hu _)

def wide (R : ℝ) (i j : I) := (C.finite_offsets i j R).toFinset
def close (ρ : ℝ) (i j : I) := (C.wide ρ i j).filter fun u => ‖C.disp i j u‖ < ρ

@[simp] theorem mem_wide (R : ℝ) (i j : I) (u : Λ) :
    u ∈ C.wide R i j ↔ ‖C.disp i j u‖ ≤ R := Set.Finite.mem_toFinset _

@[simp] theorem mem_close (ρ : ℝ) (i j : I) (u : Λ) :
    u ∈ C.close ρ i j ↔ ‖C.disp i j u‖ < ρ := by
  simp only [close, Finset.mem_filter, mem_wide]
  exact and_iff_right_of_imp le_of_lt

/-- All cell representatives with another actual particle strictly
nearer than ρ are deleted simultaneously. -/
def removed (ρ : ℝ) (i : I) : Prop :=
  ∃ j u, (j, u) ≠ (i, 0) ∧ ‖C.disp i j u‖ < ρ

abbrev Deleted (ρ : ℝ) := {i // C.removed ρ i}

theorem removed_iff (ρ : ℝ) (i : I) (u : Λ) :
    C.removed ρ i ↔ ∃ z, C.y z ≠ C.y (i,u) ∧ dist (C.y z) (C.y (i,u)) < ρ := by
  have he (j : I) (v : Λ) :
      dist (C.y (j,v)) (C.y (i,u)) = ‖C.disp i j (v-u)‖ := by
    rw [dist_eq_norm]
    congr 1
    simp only [disp, y, map_sub]
    abel
  constructor
  · rintro ⟨j, v, hn, h⟩
    refine ⟨(j,v+u), ?_, by rw [he, add_sub_cancel_right]; exact h⟩
    intro h'
    obtain ⟨hi, hv⟩ := Prod.mk.inj (C.distinct h')
    exact hn (Prod.ext hi (add_right_cancel (hv.trans (zero_add u).symm)))
  · rintro ⟨⟨j,v⟩, hn, h⟩
    refine ⟨j,v-u,?_,by rwa [← he]⟩
    intro h'
    obtain ⟨hi, hv⟩ := Prod.mk.inj h'
    exact hn (congrArg C.y (Prod.ext hi (sub_eq_zero.mp hv)))

theorem neighbor_removed {i j : I} {u : Λ} (hne : (j, u) ≠ (i, 0))
    (h : ‖C.disp i j u‖ < ρ) : C.removed ρ j := by
  refine ⟨i, -u, ?_, by rw [C.reverse, norm_neg]; exact h⟩
  intro e
  obtain ⟨rfl, hu⟩ := Prod.mk.inj e
  exact hne (Prod.ext rfl (neg_eq_zero.mp hu))

theorem retained_separated {p q : I × Λ} (hp : ¬ C.removed ρ p.1) (hne : p ≠ q) :
    ρ ≤ dist (C.y p) (C.y q) := by
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  by_contra! h
  apply hp
  refine ⟨j, v - u, ?_, ?_⟩
  · intro e
    obtain ⟨he, hv⟩ := Prod.mk.inj e
    exact hne (Prod.ext he.symm (sub_eq_zero.mp hv).symm)
  · rw [dist_comm, dist_eq_norm] at h
    simpa only [disp, y, map_sub, add_sub_assoc, sub_sub, add_comm (C.shift u) (C.site i)] using
      (show ‖C.y (j, v) - C.y (i, u)‖ < ρ from h)

/-- The geometric directed-neighbor data on the deleted subconfiguration. -/
def network (D : Boxes E B ρ) : Crowding.Periodic (C.Deleted ρ) D.centers Λ where
  wide i j := C.wide B i.val j.val
  close i j := C.close ρ i.val j.val
  tile i j u := D.tile (C.disp i.val j.val u)
  reverse i j u hu := by
    rw [mem_wide, C.reverse, norm_neg]
    exact (C.mem_wide ..).mp hu
  diameter i j k u v hu hv e := by
    rw [mem_close, C.recenter i.val]
    exact D.diameter _ _ ((C.mem_wide ..).mp hu) ((C.mem_wide ..).mp hv) e

variable [Fintype I]

/-- Labels in the large ball, before any particles are removed. -/
def ball (R : ℝ) (i : I) : Finset (I × Λ) :=
  Finset.univ.biUnion fun j => (C.wide R i j).image (fun u => (j,u))

theorem mem_ball (R : ℝ) (i : I) (z : I × Λ) :
    z ∈ C.ball R i ↔ ‖C.disp i z.1 z.2‖ ≤ R := by
  rcases z with ⟨j,u⟩
  simp [ball, Finset.mem_biUnion]

def kept (ρ B : ℝ) (i : I) := (C.ball B i).filter fun z => ¬ C.removed ρ z.1

theorem kept_bound (D : Boxes E B ρ) (i : I) :
    (C.kept ρ B i).card ≤ Fintype.card D.centers := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun z => D.tile (C.disp i z.1 z.2))
    (fun _ _ => Finset.mem_univ _)
  rintro ⟨j,u⟩ hj ⟨k,v⟩ hk h
  obtain ⟨h₁, hkeep⟩ := Finset.mem_filter.mp hj
  have h₂ := (Finset.mem_filter.mp hk).1
  have hc := D.diameter _ _ ((C.mem_ball B i _).mp h₁) ((C.mem_ball B i _).mp h₂) h
  rw [← C.recenter i j k u v] at hc
  by_contra ne
  apply hkeep
  refine ⟨k, v-u, ?_, hc⟩
  intro he
  obtain ⟨he', hv⟩ := Prod.mk.inj he
  exact ne (Prod.ext he'.symm (sub_eq_zero.mp hv).symm)

def forget (ρ : ℝ) (z : Σ _ : C.Deleted ρ, Λ) : I × Λ := (z.1.val, z.2)

omit [Fintype I] in
theorem forget_inj : Function.Injective (C.forget ρ) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ he
  obtain ⟨h, rfl⟩ := Prod.mk.inj he
  obtain rfl : j = k := Subtype.ext h
  rfl

theorem slots_bound (D : Boxes E B ρ) (i : C.Deleted ρ) :
    Fintype.card (C.ball B i.val) ≤ Fintype.card D.centers +
      (Crowding.Periodic.images (C.network D).wide i).card := by
  let S := (C.ball B i.val).filter fun z => C.removed ρ z.1
  have sub : S ⊆ (Crowding.Periodic.images (C.network D).wide i).image (C.forget ρ) := by
    rintro ⟨j,u⟩ hz
    obtain ⟨hj, hr⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_image.mpr ⟨⟨⟨j,hr⟩,u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact (C.mem_wide ..).mpr ((C.mem_ball ..).mp hj)
  have hs := (Finset.card_le_card sub).trans Finset.card_image_le
  have hk := C.kept_bound D i.val
  have sum : S.card + (C.kept ρ B i.val).card = (C.ball B i.val).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Fintype.card_coe, ← sum, add_comm]
  exact add_le_add hk hs

private theorem mem_others {J T : Type} [Fintype J] (P : Crowding.Periodic J T Λ)
    (i : J) (z : Σ _ : J, Λ) :
    z ∈ P.others i ↔ z ≠ ⟨i,0⟩ ∧ z ∈ Crowding.Periodic.images P.close i :=
  Finset.mem_erase

theorem bad (D : Boxes E B ρ) (i : C.Deleted ρ) : ((C.network D).others i).Nonempty := by
  obtain ⟨j, u, hj, hv⟩ := i.property
  let k : C.Deleted ρ := ⟨j, C.neighbor_removed hj hv⟩
  refine ⟨⟨k,u⟩, (mem_others ..).mpr ⟨?_, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,?_⟩⟩⟩
  · exact fun he => hj (congrArg (C.forget ρ) he)
  · exact (C.mem_close ..).mpr hv

/-- Only the untranslated anchor is excluded. The other images with the
same cell label still contribute to the smooth near-neighbor sum. -/
def near (ρ : ℝ) (i : I) := (C.ball (2*ρ) i).erase (i,0)

def weight (θ : ℝ → ℝ) (i : I) (z : I × Λ) : ℝ := θ (‖C.disp i z.1 z.2‖ ^ 2)

def mass (ρ : ℝ) (θ : ℝ → ℝ) (i : I) :=
  ∑ z : C.near ρ i, C.weight θ i z.val

def pressure (ρ : ℝ) (θ : ℝ → ℝ) (a : ℕ) := ∑ i, C.mass ρ θ i ^ a

theorem support (hρ : 0 < ρ) {i : I} {z : I × Λ} (ne : z ≠ (i,0))
    (hit : C.weight (window ρ) i z ≠ 0) : z ∈ C.near ρ i := by
  refine Finset.mem_erase.mpr ⟨ne, (C.mem_ball ..).mpr ?_⟩
  by_contra! bad
  apply hit
  apply outside hρ
  nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ρ) bad.le 2]

theorem pressure_zero (hρ : 0 < ρ) (a : ℕ) (ha : 0 < a)
    (spacing : ∀ z w, z ≠ w → 2 * ρ ≤ dist (C.y z) (C.y w)) :
    C.pressure ρ (window ρ) a = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : C.mass ρ (window ρ) i = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    have hd := spacing z.val (i,0) (Finset.mem_erase.mp z.property).1
    have he : C.y (i,0) = C.site i := by simp [y]
    rw [dist_eq_norm, he] at hd
    apply outside hρ
    change 4 * ρ ^ 2 ≤ ‖C.y z.val - C.site i‖ ^ 2
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ρ) hd 2]
  rw [h, zero_pow ha.ne']

theorem near_lt (D : Boxes E B ρ) (i : C.Deleted ρ) (z : (C.network D).others i) :
    ‖C.disp i.val (C.forget ρ z.val).1 (C.forget ρ z.val).2‖ < ρ :=
  (C.mem_close ..).mp (Finset.mem_sigma.mp ((mem_others ..).mp z.property).2).2

def place (D : Boxes E B ρ) (hρ : 0 < ρ) (i : C.Deleted ρ) :
    (C.network D).others i ↪ C.near ρ i.val where
  toFun z := ⟨C.forget ρ z.val, by
    refine Finset.mem_erase.mpr ⟨?_, (C.mem_ball ..).mpr ?_⟩
    · intro h
      exact ((mem_others ..).mp z.property).1 (C.forget_inj h)
    · linarith only [C.near_lt D i z,hρ]⟩
  inj' := fun _ _ h => Subtype.ext (C.forget_inj (congrArg Subtype.val h))

theorem pressure_sub (ρ : ℝ) (θ : ℝ → ℝ) (hn : ∀ d, 0 ≤ θ d) (a : ℕ) :
    (∑ i : C.Deleted ρ, C.mass ρ θ i.val ^ a) ≤ C.pressure ρ θ a := by
  unfold pressure
  apply Finset.sum_le_sum_of_injOn (g := fun i => C.mass ρ θ i ^ a)
    (fun i : C.Deleted ρ => i.val) Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun _ _ => le_rfl)
  exact fun _ _ _ => pow_nonneg (Finset.sum_nonneg fun _ _ => hn _) _

theorem repel (D : Boxes E B ρ) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (a : ℕ) (ha : 2 ≤ a) (θ : ℝ → ℝ) (hn : ∀ d, 0 ≤ θ d)
    (flat : ∀ d, 0 ≤ d → d ≤ ρ ^ 2 → θ d = 1)
    {J : Type} [Fintype J] {A : C.Deleted ρ → Type} [∀ i, Fintype (A i)]
    (code : ∀ i, A i ↪ J × (Fin a → C.ball B i.val))
    {K : ℝ} (hK : 0 ≤ K) (cost : ∀ i, A i → ℝ) (lower : ∀ i t, -K ≤ cost i t)
    (base : ℝ) :
    base + (Fintype.card (C.Deleted ρ) : ℝ) ≤ base + (∑ i, ∑ t, cost i t) +
      (K * Fintype.card J * (D.centers.card : ℝ) ^ a *
        (4 * (D.centers.card : ℝ)) ^ a + 1) * C.pressure ρ θ a := by
  let : Nonempty D.centers := ⟨D.tile 0⟩
  rw [← Fintype.card_coe]
  refine (C.network D).repel a ha ?_ ?_ (C.bad D) (C.place D hρ)
    (fun i z => C.weight θ i.val z.val) (fun _ _ => hn _) ?_ code (C.slots_bound D) hK cost lower
    (C.pressure_sub ρ θ hn a) base
  · intro i
    exact (C.mem_wide B i.val i.val 0).mpr (by simpa using hB)
  · intro i
    exact (C.mem_close ρ i.val i.val 0).mpr (by simpa using hρ)
  · intro i z
    exact flat _ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (C.near_lt D i z).le 2)

/-! ## Encoding newly restored unordered clusters -/

private theorem encode_finset {W : Type} (V S : Finset W) (z : W) (hz : z ∈ S)
    (hV : S ⊆ V) (a : ℕ) (ha : S.card ≤ a + 1) :
    ∃ u : Fin a → V, ∀ x, x ∈ S ↔ x = z ∨ ∃ i, (u i).val = x := by
  have bound : Fintype.card (S.erase z) ≤ Fintype.card (Fin a) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have := Finset.card_erase_add_one hz
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let u (i : Fin a) : V :=
    if h : ∃ x : S.erase z, e x = i then
      ⟨h.choose.val, hV (Finset.mem_of_mem_erase h.choose.property)⟩
    else ⟨z, hV hz⟩
  refine ⟨u, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    by_cases h : x = z
    · exact Or.inl h
    let y : S.erase z := ⟨x, Finset.mem_erase.mpr ⟨h,hx⟩⟩
    have hit : ∃ t, e t = e y := ⟨y,rfl⟩
    refine Or.inr ⟨e y, ?_⟩
    unfold u
    rw [dite_eq_left hit]
    exact congrArg Subtype.val (e.injective hit.choose_spec)
  · rintro (rfl | ⟨i,rfl⟩)
    · exact hz
    · unfold u
      split
      next h => exact Finset.mem_of_mem_erase h.choose.property
      next => exact hz

def translate (S : Finset (I × Λ)) (t : Λ) : Finset (I × Λ) :=
  S.image fun z => (z.1, z.2 + t)

omit [Fintype I] in
theorem translate_add (S : Finset (I × Λ)) (t u : Λ) :
    translate (translate S t) u = translate S (t + u) := by
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]

omit [Fintype I] in
theorem translate_zero (S : Finset (I × Λ)) : translate S 0 = S := by
  simp [translate]

def diameter (B : ℝ) (S : Finset (I × Λ)) :=
  ∀ x ∈ S, ∀ y ∈ S, dist (C.y x) (C.y y) ≤ B

omit [Fintype I] in
theorem anchored (S : Finset (I × Λ)) (z : I × Λ) (hz : z ∈ S) :
    (z.1, (0 : Λ)) ∈ translate S (-z.2) :=
  Finset.mem_image.mpr ⟨z, hz, Prod.ext rfl (add_neg_cancel _)⟩

theorem inside_ball {S : Finset (I × Λ)} (hd : C.diameter B S)
    {z : I × Λ} (hz : z ∈ S) : translate S (-z.2) ⊆ C.ball B z.1 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  rw [mem_ball]
  have he : C.disp z.1 v.1 (v.2 + -z.2) = C.y v - C.y z := by
    simp only [disp, y, map_add, map_neg]
    abel
  simpa only [dist_eq_norm, he] using hd v hv z hz

variable {A J : Type}

/-- A cluster is charged to one of its removed particles. Translating this
particle to the chosen cell representative is reversible modulo periods. -/
theorem encode_orbits (a : ℕ) (tag : A → J) (S : A → Finset (I × Λ))
    (small : ∀ t, (S t).card ≤ a + 1) (hd : ∀ t, C.diameter B (S t))
    (hit : ∀ t, ∃ z ∈ S t, C.removed ρ z.1)
    (unique : ∀ t u v, tag t = tag u → translate (S t) v = S u → t = u) :
    ∃ root : A → C.Deleted ρ, ∀ i : C.Deleted ρ,
      Nonempty ({t : A // root t = i} ↪ J × (Fin a → C.ball B i.val)) := by
  choose z hz hr using hit
  let root (t : A) : C.Deleted ρ := ⟨(z t).1, hr t⟩
  refine ⟨root, ?_⟩
  intro i
  let T := {t : A // root t = i}
  let normed (t : T) := translate (S t.val) (-(z t.val).2)
  have enc (t : T) : ∃ u : Fin a → C.ball B i.val, ∀ x,
      x ∈ normed t ↔ x = (i.val, (0 : Λ)) ∨ ∃ j, (u j).val = x := by
    have he : (z t.val).1 = i.val := congrArg Subtype.val t.property
    apply encode_finset
    · rw [← he]
      exact anchored _ _ (hz _)
    · rw [← he]
      exact C.inside_ball (hd _) (hz _)
    · exact Finset.card_image_le.trans (small _)
  choose u hu using enc
  refine ⟨⟨fun t => (tag t.val, u t), ?_⟩⟩
  intro t w h
  obtain ⟨ht, he⟩ := Prod.mk.inj h
  have hs : normed t = normed w := by
    ext x
    rw [hu, hu, he]
  apply Subtype.ext
  apply unique _ _ (-(z t.val).2 + (z w.val).2) ht
  rw [← translate_add, show translate (S t.val) (-(z t.val).2) = normed w from hs]
  unfold normed
  rw [translate_add, neg_add_cancel, translate_zero]

/-- Uniform absorption for any family of newly restored clusters. The
only cluster data are the bounded number of kernel types, their support
orbits, their diameter, order and a common lower bound on one term. -/
theorem repel_orbits [Fintype A] [Fintype J] (D : Boxes E B ρ)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (a : ℕ) (ha : 2 ≤ a)
    (θ : ℝ → ℝ) (hn : ∀ d, 0 ≤ θ d)
    (flat : ∀ d, 0 ≤ d → d ≤ ρ ^ 2 → θ d = 1)
    (tag : A → J) (S : A → Finset (I × Λ))
    (small : ∀ t, (S t).card ≤ a + 1) (hd : ∀ t, C.diameter B (S t))
    (hit : ∀ t, ∃ z ∈ S t, C.removed ρ z.1)
    (unique : ∀ t u v, tag t = tag u → translate (S t) v = S u → t = u)
    {K : ℝ} (hK : 0 ≤ K) (cost : A → ℝ) (lower : ∀ t, -K ≤ cost t) (base : ℝ) :
    base + (Fintype.card (C.Deleted ρ) : ℝ) ≤ base + (∑ t, cost t) +
      (K * Fintype.card J * (D.centers.card : ℝ) ^ a *
        (4 * (D.centers.card : ℝ)) ^ a + 1) * C.pressure ρ θ a := by
  obtain ⟨root, enc⟩ := C.encode_orbits a tag S small hd hit unique
  rw [← Fintype.sum_fiberwise root cost]
  exact C.repel D hB hρ a ha θ hn flat (fun i => (enc i).some) hK
    (fun _ t => cost t.val) (fun _ t => lower t.val) base

end Cell

/-- Choose the repulsion coefficient before the period lattice, its
population, and all newly restored clusters are known. The cost sum uses
one representative for each charged support orbit of each kernel type. -/
theorem uniform (E : Type) [NormedAddCommGroup E] [ProperSpace E]
    {B ρ K : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (a : ℕ) (ha : 2 ≤ a) (J : Type) [Fintype J] :
    ∃ L : ℝ, 0 < L ∧
      ∀ (I Λ A : Type) [Fintype I] [AddCommGroup Λ] [Fintype A]
        (C : Cell I Λ E) (tag : A → J) (S : A → Finset (I × Λ)),
        (∀ t, (S t).card ≤ a + 1) → (∀ t, C.diameter B (S t)) →
        (∀ t, ∃ z ∈ S t, C.removed ρ z.1) →
        (∀ t u v, tag t = tag u → Cell.translate (S t) v = S u → t = u) →
        ∀ cost : A → ℝ, (∀ t, -K ≤ cost t) → ∀ base : ℝ,
          base + (Fintype.card (C.Deleted ρ) : ℝ) ≤
            base + (∑ t, cost t) + L * C.pressure ρ (window ρ) a := by
  let D := boxes E B hρ
  refine ⟨K * Fintype.card J * (D.centers.card : ℝ) ^ a *
    (4 * (D.centers.card : ℝ)) ^ a + 1, by positivity, ?_⟩
  intro I Λ A _ _ _ C tag S small hd hit unique cost lower base
  exact C.repel_orbits D hB hρ a ha (window ρ) (window_nonneg ρ) (fun _ _ h => flat hρ h)
    tag S small hd hit unique hK cost lower base

end
end PairLab.Packing
