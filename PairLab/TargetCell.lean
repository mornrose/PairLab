module

public import PairLab.ReferenceLaw
public import PairLab.OrbitLaw

@[expose] public section

/-! On the reference crystal, count ordered placements with a cell root
once, then reindex by the linear part and root modulo periods. Distinct
placements are retained even when their views as point sets coincide. -/

namespace PairLab.TargetCell
open Geometry FrameMatrix FrameWindow Template PhysicalLaw Certificate Periodic
open scoped Classical Matrix
noncomputable section

variable {E B W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B}

def Separated (a : B → Space) : Prop :=
  ∀ j k r, a j - a k = embed r → j = k

def cell (L : Module.Basis (Fin 3) ℝ E) (a : B → Space) (sep : Separated a) :
    Packing.Cell B Lattice E :=
  Packing.Cell.ofBasis L (fun j => L.equivFun.symm (a j)) (by
    intro j k r h
    apply sep j k r
    apply L.equivFun.symm.injective
    rw [map_sub]
    exact h)

abbrev Label (B : Type) := B × Lattice
abbrev Candidate (B : Type) := Σ _ : B, OrbitLaw.Frame (Label B)

variable (sep : Separated a)

theorem site_coord (z : Label B) :
    L.equivFun ((cell L a sep).y z) = a z.1 + embed z.2 := by
  change L.equivFun (L.equivFun.symm (a z.1) + L.equivFun.symm (embed z.2)) = _
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem site_mem (L : Module.Basis (Fin 3) ℝ E) (z : Label B) :
    (cell L a sep).y z ∈ physical L a := ⟨z.1, z.2, site_coord sep z⟩

theorem site_cover {y : E} (hy : y ∈ physical L a) : ∃ z, (cell L a sep).y z = y := by
  obtain ⟨j, r, hr⟩ := hy
  exact ⟨(j,r), L.equivFun.injective ((site_coord _ _).trans hr.symm)⟩

theorem cell_range (L : Module.Basis (Fin 3) ℝ E) :
    Set.range (cell L a sep).y = physical L a := by
  ext y
  exact ⟨by rintro ⟨z, rfl⟩; exact site_mem sep L z, site_cover sep⟩

theorem cell_root (L : Module.Basis (Fin 3) ℝ E) (j : B) :
    (cell L a sep).y (j,0) = L.equivFun.symm (a j) := by
  rw [Packing.Cell.y, map_zero, add_zero]
  rfl

theorem ball_iff [Fintype B] (L : Module.Basis (Fin 3) ℝ E) (j : B) (R : ℝ) (z : Label B) :
    z ∈ (cell L a sep).ball R j ↔ dist ((cell L a sep).y z) (L.equivFun.symm (a j)) ≤ R := by
  rw [Packing.Cell.mem_ball, dist_eq_norm]
  rfl

variable (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)

/-- Extra room for the crowding window can be imposed when choosing the
plan. The built-in factor six alone would not imply this factor eight. -/
def Spaced : Prop := ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 8 * p.ε ≤ dist x y

theorem spaced_of_rho
    (gap : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 2 * p.params.ρ ≤ dist x y) :
    Spaced s p := by
  intro x hx y hy ne
  have h := gap x hx y hy ne
  change 2 * (4*p.ε) ≤ _ at h
  linarith only [h]

theorem choose_plan [Fintype B] (initial : Finset Space) (lower : ℝ) {cap : ℝ}
    (hcap : 0 < cap) :
    ∃ p : Plan L a s.u s.t, initial ⊆ p.Q ∧ lower < p.R ∧ p.ε < cap ∧ Spaced s p := by
  obtain ⟨δ, pos, particles, _⟩ := Template.spacing L a ∅
  obtain ⟨p, sub, large, small⟩ :=
    prepare s initial lower (lt_min hcap (div_pos pos (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp small
  exact ⟨p, sub, large, h₁, fun x hx y hy ne =>
    (show 8 * p.ε ≤ δ by linarith).trans (particles x hx y hy ne)⟩

theorem template_injective : Function.Injective (template L s.u s.t) := by
  let f := L.equivFun ∘ template L s.u s.t
  have range : Set.range f = s.frame := Set.ext fun x => (template_range L s.u s.t x).symm
  have eq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 5)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, range,
      s.five_sites, Finset.card_univ, Fintype.card_fin]
  have inj := Finset.card_image_iff.mp eq
  exact fun j k h => inj (Finset.mem_univ j) (Finset.mem_univ k) (congrArg L.equivFun h)

def cfg (U : Candidate B) : Frame E := (cell L a sep).y ∘ U.2

def Match (U : Candidate B) (j : s.Index) : Prop :=
  RealData.q (s.root j) = RealData.q (a U.1) ∧
  ∀ k, cfg (L := L) sep U k = L.equivFun.symm (a U.1) + j.val.1 (template L s.u s.t k)

include p in
theorem match_unique {U : Candidate B} {j k : s.Index}
    (hj : Match sep s U j) (hk : Match sep s U k) : j = k := by
  have eq : j.val.1.toLinearEquiv.toLinearMap = k.val.1.toLinearEquiv.toLinearMap := by
    apply p.basis.ext
    intro m
    have h := add_left_cancel ((hj.2 (axis m)).symm.trans (hk.2 (axis m)))
    rw [p.based.2] at h
    exact h
  have iso : j.val.1 = k.val.1 := LinearIsometryEquiv.ext fun x => LinearMap.congr_fun eq x
  exact Subtype.ext (Prod.ext iso ((s.root_residue j).symm.trans
    (hj.1.trans (hk.1.symm.trans (s.root_residue k)))))

theorem frame_unique {U V : Candidate B} {j : s.Index}
    (hU : Match sep s U j) (hV : Match sep s V j) : U = V := by
  have eq : U.1 = V.1 := RealData.injective a sep (hU.1.symm.trans hV.1)
  have emb : U.2 = V.2 := by
    apply Function.Embedding.ext
    intro k
    apply (cell L a sep).distinct
    exact (hU.2 k).trans (by rw [eq]; exact (hV.2 k).symm)
  cases U
  cases V
  simp_all

variable [Fintype B]

def region (j : B) := (cell L a sep).ball p.params.reach j

def allFrames : Finset (Candidate B) :=
  Finset.univ.sigma fun j => OrbitLaw.headed (j,0) (region sep s p j)

def hits : Finset (Candidate B) :=
  (allFrames sep s p).filter fun U =>
    gate (template L s.u s.t) p.params.cutoffRad (cfg (L := L) sep U) ≠ 0

theorem mem_hits (U : Candidate B) :
    U ∈ hits sep s p ↔ (∀ k, U.2 k ∈ region sep s p U.1) ∧ U.2 0 = (U.1,0) ∧
      gate (template L s.u s.t) p.params.cutoffRad (cfg (L := L) sep U) ≠ 0 := by
  simp only [hits, allFrames, Finset.mem_filter, Finset.mem_sigma, OrbitLaw.mem_headed,
    Finset.mem_univ, true_and, and_assoc]

theorem anchor {U : Candidate B} (hu : U ∈ hits sep s p) :
    cfg (L := L) sep U 0 = L.equivFun.symm (a U.1) := by
  rw [cfg, Function.comp_apply, ((mem_hits sep s p U).mp hu).2.1, cell_root]

/-- Each listed placement has a unique root in the cell representatives.
Translating the frame by that period keeps its vertices in the crystal. -/
theorem has_frame (j : s.Index) : ∃ U ∈ hits sep s p, Match sep s U j := by
  obtain ⟨b, hb⟩ := (RealData.point_iff a _).mp (s.root_mem j)
  rw [RealData.b_apply] at hb
  let u := place j.val.1 (L.equivFun.symm (a b)) (template L s.u s.t)
  have zero : u 0 = L.equivFun.symm (a b) := by
    simp only [u, place, p.based.1, map_zero, add_zero]
  have inside (k : Fin 5) : u k ∈ physical L a := by
    obtain ⟨r, hr⟩ := (RealData.q_eq _ _).mp hb
    have he : L.equivFun (placed s j k) ∈ CommonRead.points a := placed_inside s j k
    have same : L.equivFun (placed s j k) = L.equivFun (u k) + embed r := by
      simp only [placed, place, u, map_add, LinearEquiv.apply_symm_apply, hr]
      abel
    rw [same, CommonRead.periodic] at he
    exact he
  choose f hf using fun k => site_cover sep (inside k)
  have inj : Function.Injective f := by
    intro k m he
    have e : u k = u m := (hf k).symm.trans ((congrArg (cell L a sep).y he).trans (hf m))
    exact template_injective s (j.val.1.injective (add_left_cancel e))
  let U : Candidate B := ⟨b, ⟨f, inj⟩⟩
  have eq : cfg (L := L) sep U = u := funext hf
  have gate_one' : gate (template L s.u s.t) p.params.cutoffRad u = 1 := by
    apply gate_one _ _ p.small
    unfold u
    rw [defect_place, (defect_zero_iff _ _).mpr (fun _ _ => rfl)]
    exact sq_nonneg _
  have nonzero := gate_one'.trans_ne one_ne_zero
  refine ⟨U, (mem_hits sep s p U).mpr ⟨?_, ?_, eq.symm ▸ nonzero⟩, hb, ?_⟩
  · intro k
    rw [region, ball_iff]
    change dist ((cell L a sep).y (f k)) (L.equivFun.symm (a b)) ≤ _
    rw [hf, ← zero]
    exact Params.vertex p.sound nonzero k
  · apply (cell L a sep).distinct
    change (cell L a sep).y (f 0) = (cell L a sep).y (b,0)
    rw [hf, zero, cell_root]
  · intro k
    exact hf k

def sample (U : Candidate B) (k : region sep s p U.1) :=
  (cell L a sep).y k.val

theorem sample_covers {U : Candidate B} (h : U ∈ hits sep s p) :
    ∀ y ∈ physical L a, dist y (cfg (L := L) sep U 0) ≤ p.outer →
      ∃ k, sample sep s p U k = y := by
  intro y hy hd
  obtain ⟨z, rfl⟩ := site_cover sep hy
  rw [anchor sep s p h] at hd
  have sub : p.outer ≤ p.params.reach := le_max_left _ _
  exact ⟨⟨z, (ball_iff sep L _ _ z).mpr (hd.trans sub)⟩, rfl⟩

/-- On a true placement the larger interaction ball contains every site
needed by the outer collar. The exact-read theorem still applies when
additional sites beyond the collar are included. -/
theorem has_index {U : Candidate B} (h : U ∈ hits sep s p) :
    letI := s.coordinateAction
    ∃ j : s.Index, Match sep s U j ∧
      gate (template L s.u s.t) p.params.cutoffRad (cfg (L := L) sep U) = 1 ∧
      (p.scene (cfg (L := L) sep U) (sample sep s p U)).penalty = 0 ∧
      Periodic.raw (p.scene (cfg (L := L) sep U) (sample sep s p U)) =
        WindowInputs.mask p.Q (CommonRead.view a s.direction s.root j) := by
  let inst := s.coordinateAction
  let u := cfg (L := L) sep U
  have on : p.active p.params.cutoffRad u :=
    ⟨p.small, min_le_right _ _, ((mem_hits sep s p U).mp h).2.2⟩
  have valid (k : Fin 5) : u k ∈ physical L a := site_mem sep L _
  have inj : Function.Injective (sample sep s p U) :=
    (cell L a sep).distinct.comp Subtype.val_injective
  obtain ⟨one, zero, j, root, pose, read⟩ :=
    actual_readings s p on valid (sample sep s p U) inj
      (fun _ => site_mem sep L _) (sample_covers sep s p h)
  have here : u 0 = L.equivFun.symm (a U.1) := anchor sep s p h
  rw [here, LinearEquiv.apply_symm_apply] at root
  refine ⟨j, ⟨root, fun k => (pose k).trans (by rw [here])⟩, one, zero, ?_⟩
  funext z
  unfold Periodic.raw WindowInputs.mask
  split
  · next hz => exact read ⟨z, hz⟩
  · rfl

/-- A bijection of labels independent of any choice of energy coefficients.
The two uniqueness directions distinguish root classes from directions. -/
theorem bijection :
    ∃ f : (hits sep s p) ≃ s.Index, ∀ U : hits sep s p, Match sep s U.val (f U) := by
  let inst := s.coordinateAction
  choose f hf using fun U : hits sep s p => has_index sep s p U.property
  have inj : Function.Injective f := by
    intro U V he
    apply Subtype.ext
    exact frame_unique sep s (hf U).1 (by rw [he]; exact (hf V).1)
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨U, hu, h⟩ := has_frame sep s p j
    exact ⟨⟨U, hu⟩, match_unique sep s p (hf ⟨U, hu⟩).1 h⟩
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun U => (hf U).1⟩

def Outer (P : s.Index → Finset E) : Prop :=
  ∀ j y, y ∈ P j ↔ y ∈ physical L a ∧ dist y (placed s j 0) ≤ p.outer

variable (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) {P : s.Index → Finset E}

def item (U : Candidate B) : ℝ :=
  (p.params.law sch w c).localPrice (cell L a sep).y (cfg (L := L) sep U)
    (region sep s p U.1)

theorem match_price (hP : Outer s p P) {U : Candidate B} (hu : U ∈ hits sep s p)
    {j : s.Index} (match_j : Match sep s U j) :
    item sep s p sch w c U =
      (p.params.law sch w c).localPrice (fun y : P j => y.val) (placed s j) Finset.univ := by
  let inst := s.coordinateAction
  obtain ⟨k, hk, one, zero, read⟩ := has_index sep s p hu
  obtain rfl := match_unique sep s p hk match_j
  obtain ⟨V, hv, value⟩ := true_cost s p sch w c k
  have eq : V = P k := Finset.ext fun y => (hv y).trans (hP k y).symm
  subst V
  unfold item
  rw [OrbitLaw.price_subtype, p.local_price]
  change price sch w _ (MvPolynomial.C (p.scene _ (sample sep s p U)).penalty)
    (Periodic.raw (p.scene _ (sample sep s p U))) = _
  rw [one, zero, read, value]

theorem item_zero {U : Candidate B} (hu : U ∈ allFrames sep s p)
    (miss : U ∉ hits sep s p) : item sep s p sch w c U = 0 := by
  have h : gate (template L s.u s.t) p.params.cutoffRad (cfg (L := L) sep U) = 0 :=
    not_not.mp (fun ne => miss (Finset.mem_filter.mpr ⟨hu, ne⟩))
  rw [item, EnergyLaw.Law.localPrice, EnergyLaw.Law.cost, price, Penalty.frame_eval]
  rw [show (p.params.law sch w c).gate (cfg (L := L) sep U) = 0 from h, zero_mul]

theorem frame_sum (hP : Outer s p P) :
    letI := s.enumeration
    (∑ j, ∑ f ∈ OrbitLaw.headed (j,0) (region sep s p j),
      (p.params.law sch w c).localPrice (cell L a sep).y
        ((cell L a sep).y ∘ f) (region sep s p j)) =
    ∑ j : s.Index, (p.params.law sch w c).localPrice (fun y : P j => y.val)
      (placed s j) Finset.univ := by
  let inst := s.enumeration
  obtain ⟨f, hf⟩ := bijection sep s p
  rw [Finset.sum_sigma']
  change (∑ U ∈ allFrames sep s p, item sep s p sch w c U) = _
  have sub : hits sep s p ⊆ allFrames sep s p := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub (fun U hu hn => item_zero sep s p sch w c hu hn),
    ← Finset.sum_coe_sort]
  exact Fintype.sum_equiv f _ _
    (fun U => match_price sep s p sch w c hP U.property (hf U))

theorem pressure_zero (space : Spaced s p) :
    (cell L a sep).pressure p.params.ρ (Packing.window p.params.ρ) 104 = 0 := by
  apply Packing.Cell.pressure_zero _ p.sound.rho _ (by decide)
  intro z y ne
  have gap := space _ (site_mem sep L z) _ (site_mem sep L y)
    (fun he => ne ((cell L a sep).distinct he))
  change 2 * (4 * p.ε) ≤ _
  linarith only [gap]

/-- Exact equality with the unnormalized reference cell after removing
the one-per-particle baseline. Both retained and rejected placements
are included in the reindexing. -/
theorem fee_eq (space : Spaced s p) (hP : Outer s p P) :
    (∑ j, OrbitLaw.fee (p.params.law sch w c) (cell L a sep).y (j,0)
      ((cell L a sep).ball p.params.reach j)) =
      targetEnergy s p sch w c P - (Fintype.card B : ℝ) := by
  rw [OrbitLaw.charge_cell sch w c p.sound (cell L a sep), pressure_zero sep s p space,
    mul_zero, add_zero, targetEnergy, add_sub_cancel_left]
  exact frame_sum sep s p sch w c hP

theorem calibrated_fee
    (gap : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 2 * p.params.ρ ≤ dist x y)
    (reference : ∃ P, Outer s p P ∧ targetEnergy s p sch w c P = 0) :
    (∑ j, OrbitLaw.fee (p.params.law sch w c) (cell L a sep).y (j,0)
      ((cell L a sep).ball p.params.reach j)) = -(Fintype.card B : ℝ) := by
  obtain ⟨P, hp, hz⟩ := reference
  rw [fee_eq sep s p sch w c (spaced_of_rho s p gap) hp, hz, zero_sub]

/-- The physical unordered orbit sum is the reference energy without
the constant. The finite representative family contains only nonzero
two- through 105-particle supports. -/
theorem orbit_sum (space : Spaced s p) (hP : Outer s p P) (order : Verified.Order105 sch w) :
    let C := cell L a sep
    let D := p.params.law sch w c
    ∃ R ⊆ Periodize.candidates (C.ball p.params.reach),
      (∀ T ∈ R, 2 ≤ T.card ∧ T.card ≤ 105 ∧ Periodize.interaction D.family C.y T ≠ 0) ∧
      (∀ S, Periodize.interaction D.family C.y S ≠ 0 →
        ∃! T, T ∈ R ∧ Periodize.Related S T) ∧
      (∑ T ∈ R, Periodize.interaction D.family C.y T) =
        targetEnergy s p sch w c P - (Fintype.card B : ℝ) := by
  obtain ⟨R, sub, nz, once, eq⟩ := OrbitLaw.physical sch w c p.sound order (cell L a sep)
  exact ⟨R, sub, nz, once, eq.trans (fee_eq sep s p sch w c space hP)⟩

/-- Per-particle energy of the actual unordered supports of the reference
cell, after removing the baseline. -/
theorem per_particle
    (gap : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 2 * p.params.ρ ≤ dist x y)
    (reference : ∃ P, Outer s p P ∧ targetEnergy s p sch w c P = 0)
    (order : Verified.Order105 sch w) :
    let C := cell L a sep
    let D := p.params.law sch w c
    ∃ R ⊆ Periodize.candidates (C.ball p.params.reach),
      (∀ T ∈ R, 2 ≤ T.card ∧ T.card ≤ 105 ∧ Periodize.interaction D.family C.y T ≠ 0) ∧
      (∀ S, Periodize.interaction D.family C.y S ≠ 0 →
        ∃! T, T ∈ R ∧ Periodize.Related S T) ∧
      (∑ T ∈ R, Periodize.interaction D.family C.y T) / (Fintype.card B : ℝ) = -1 := by
  have hn : (Fintype.card B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)).ne'
  obtain ⟨R, sub, nz, once, eq⟩ := OrbitLaw.physical sch w c p.sound order (cell L a sep)
  refine ⟨R, sub, nz, once, ?_⟩
  rw [eq, calibrated_fee sep s p sch w c gap reference, neg_div, div_self hn]

/-- In calibrated reference data the same sum is exactly minus the
number of cell particles. The plan and the pressure coefficient are fixed. -/
theorem reference_sum (space : Spaced s p) {n : ℕ}
    {o : Degree.Orientation Space Space W} :
    letI := s.coordinateAction
    letI := s.enumeration
    ∀ {r : Prepared a s.direction s.root n (Periodic.order s.group a) o}
      {b : Assembled.Inputs Space (Periodic.order s.group a)},
      SelectedTable a s.direction s.root p.Q n o r b →
      b.g = retainedCount a s.direction →
      WindowInputs.queries ∅ o (Periodic.order s.group a) b.P ⊆ p.Q →
      Verified.Order105 (Assembled.plan r b) w →
      let C := cell L a sep
      let D := p.params.law (Assembled.plan r b) w c
      ∃ R ⊆ Periodize.candidates (C.ball p.params.reach),
        (∀ T ∈ R, 2 ≤ T.card ∧ T.card ≤ 105 ∧ Periodize.interaction D.family C.y T ≠ 0) ∧
        (∀ S, Periodize.interaction D.family C.y S ≠ 0 →
          ∃! T, T ∈ R ∧ Periodize.Related S T) ∧
        (∑ T ∈ R, Periodize.interaction D.family C.y T) = -(Fintype.card B : ℝ) := by
  let act := s.coordinateAction
  let enum := s.enumeration
  intro r b st count cover order
  obtain ⟨P, mem, zero⟩ := Template.reference s p w c st count cover
  obtain ⟨R, sub, nz, once, eq⟩ :=
    orbit_sum sep s p (Assembled.plan r b) w c space (P := P) mem order
  rw [zero, zero_sub] at eq
  exact ⟨R, sub, nz, once, eq⟩

end
end PairLab.TargetCell
