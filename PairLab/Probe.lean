module

public import PairLab.Selector
public import PairLab.CRT

@[expose] public section

/-!
The ordered 32-site test for the lower bound. A slot consists of a channel,
a label, and a choice between that label's two opposite selector layers.
Every slot is lifted to a point of the integer lattice. At an arbitrary
selector shift the destination layer chooses which forms of that point
are read. In particular a displaced test can change channels altogether.
-/

namespace PairLab.Probe
open Geometry
noncomputable section

abbrev Slot := Fin 4 × Odd.I × Bool

def slots : List Slot :=
  let four : List (Fin 4) := [0, 1, 2, 3]
  four.flatMap fun q => four.flatMap fun i => [(q, i, false), (q, i, true)]

theorem slots_length : slots.length = 32 := by rfl

theorem mem_slots (s : Slot) : s ∈ slots := by
  have hall : ∀ q i : Fin 4, ∀ b : Bool, (q, i, b) ∈ slots := by decide
  exact hall s.1 s.2.1 s.2.2

/-- Channel order x, y, z, binary. Within an odd channel the labels
are j+, j−, l+, l− with the two remaining axes in increasing order. -/
def code (s : Slot) : Triple :=
  let d : ℤ := if s.2.2 then -1 else 1
  let table : Fin 4 → Odd.I → Triple :=
    ![![(2*d,d,0), (2*d,-d,0), (2*d,0,d), (2*d,0,-d)],
      ![(d,2*d,0), (-d,2*d,0), (0,2*d,d), (0,2*d,-d)],
      ![(d,0,2*d), (-d,0,2*d), (0,d,2*d), (0,-d,2*d)],
      ![(d,0,0), (2*d,0,0), (3*d,0,0), (4*d,0,0)]]
  table s.1 s.2.1

def layer (s : Slot) : Shift := reduce 53 (point (code s))

set_option maxHeartbeats 1000000 in
theorem codes_cover : (slots.map code).toFinset = layerCodes := by decide

theorem layers_cover : (slots.map layer).toFinset = selector 53 := by
  have h := List.toFinset_map (fun c => reduce 53 (point c)) (slots.map code)
  rw [List.map_map, codes_cover] at h
  exact h

theorem layers_nodup : (slots.map layer).Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (slots.map layer).toFinset.card = (slots.map layer).length
  rw [layers_cover, selector_card (by decide : 17 ≤ 53), List.length_map, slots_length]

theorem layer_injective : Function.Injective layer := by
  intro s t h
  exact List.inj_on_of_nodup_map layers_nodup (mem_slots s) (mem_slots t) h

theorem layer_mem (s : Slot) : layer s ∈ selector 53 := by
  rw [← layers_cover, List.mem_toFinset]
  exact List.mem_map.mpr ⟨s, mem_slots s, rfl⟩

theorem mem_selector_iff (c : Shift) : c ∈ selector 53 ↔ ∃ s : Slot, layer s = c := by
  rw [← layers_cover, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_slots s, h⟩⟩

/-! ## Specifying the 31 active CRT components and lifting them -/

/-- Only the distinguished axis of each indicated modulus is nonzero.
The two private moduli correspond to the two pairs of labels. -/
def oddPart (p m n : ℕ) (i : Odd.I) (b : Bool) : CRT.Channel p m n :=
  let a := (Odd.half p : ZMod p) - Odd.target p i
  let u := if b then a + 1 else a
  let x := if b then 1 - (p : ZMod m) else 0
  let y := if b then 1 - (p : ZMod n) else 0
  ((u, 0, 0), if i = 0 ∨ i = 1 then ((x, 0), (0, 0)) else ((0, 0), (y, 0)))

def blank : CRT.Fourth := ((false, false, false), 0, 0, 0, 0)

def binaryPart (i : Odd.I) (b : Bool) : CRT.Fourth :=
  let second : Odd.I → CRT.Fourth :=
    ![((true, false, false), -2, 0, 0, 0),
      ((false, true, false), 0, -2, 0, 0),
      ((false, false, true), 0, 0, -2, 0),
      ((false, false, false), 0, 0, 0, 2)]
  if b then second i else blank

def active (s : Slot) : CRT.Active :=
  let i := s.2.1
  let b := s.2.2
  let rows : Fin 4 → CRT.First × CRT.Second × CRT.Third × CRT.Fourth :=
    ![(oddPart 3 11 13 i b, 0, 0, blank),
      (0, oddPart 5 17 19 i b, 0, blank),
      (0, 0, oddPart 7 23 29 i b, blank),
      (0, 0, 0, binaryPart i b)]
  (layer s, rows s.1)

def activeAt (r : Lattice) : CRT.Active := CRT.coordinates (CRT.reducePoint r)

theorem activeAt_layer (r : Lattice) : (activeAt r).1 = reduce 53 r := by
  simp only [activeAt, CRT.coordinates, Equiv.trans_apply, CRT.split_integer]
  funext k
  fin_cases k <;> rfl

def liftSlot (s : Slot) : Lattice := Classical.choose (CRT.lift_coordinates (active s))

theorem lift_spec (s : Slot) : activeAt (liftSlot s) = active s :=
  Classical.choose_spec (CRT.lift_coordinates (active s))

theorem lift_layer (s : Slot) : reduce 53 (liftSlot s) = layer s :=
  (activeAt_layer (liftSlot s)).symm.trans (congrArg Prod.fst (lift_spec s))

def points : List Lattice := slots.map liftSlot

theorem points_length : points.length = 32 := by rw [points, List.length_map, slots_length]

theorem points_layers : points.map (reduce 53) = slots.map layer := by
  simp only [points, List.map_map, Function.comp_def, lift_layer]

theorem points_nodup : points.Nodup := by
  apply List.Nodup.of_map (reduce 53)
  rw [points_layers]
  exact layers_nodup

/-- The layers (2,1,0) and (−1,0,−2) already distinguish every axis.
This is useful for uniqueness of the signs realizing an ordered table. -/
theorem axes_vary : ∃ r ∈ points, ∃ t ∈ points, ∀ k, r k ≠ t k := by
  have member (s : Slot) : liftSlot s ∈ points :=
    List.mem_map.mpr ⟨s, mem_slots s, rfl⟩
  have h : ∀ k, layer (0, 0, false) k ≠ layer (2, 0, true) k := by decide
  refine ⟨_, member (0, 0, false), _, member (2, 0, true), ?_⟩
  intro k he
  apply h k
  rw [← lift_layer, ← lift_layer]
  exact congrArg (fun x : ℤ => (x : ZMod 53)) he

/-! ## Reading an arbitrary list of lattice points -/

def oddPair {p m n : ℕ} (w : CRT.Channel p m n) (i : Odd.I) :
    ZMod p × ZMod (Odd.moduli m n i) :=
  (Odd.translated (fun _ => 0) w.1 i, Odd.privateForms w.2 i)

def binarySite (w : CRT.Fourth) (i : Odd.I) : Site :=
  let (x, y, z) := w.1
  let (a, b, c, d) := w.2
  ![Site.d₁ (x, a), Site.d₂ (y, b), Site.d₃ (z, c),
    Site.d₄ (bit false x y z, d)] i

/-- The antipodal bit of the destination slot has no effect on its label. -/
def readAt (s : Slot) (w : CRT.Active) : Site :=
  let i := s.2.1
  ![Site.a i (oddPair w.2.1 i), Site.b i (oddPair w.2.2.1 i),
    Site.c i (oddPair w.2.2.2.1 i), binarySite w.2.2.2.2 i] s.1

/-- The inverse is used only on the image of layer. -/
def readSite (v : Shift) (w : CRT.Active) : Site :=
  if w.1 + v ∈ selector 53 then readAt (Function.invFun layer (w.1 + v)) w else .full

theorem readSite_on {v : Shift} {w : CRT.Active} {s : Slot}
    (h : w.1 + v = layer s) : readSite v w = readAt s w := by
  unfold readSite
  rw [h, ite_eq_left (layer_mem s), Function.leftInverse_invFun layer_injective s]

theorem readSite_off {v : Shift} {w : CRT.Active}
    (h : w.1 + v ∉ selector 53) : readSite v w = .full := ite_eq_right h

def sites (L : List Lattice) (v : Shift) : List Site :=
  L.map (fun r => readSite v (activeAt r))

def diagram (L : List Lattice) (v : Shift) : Diagram := pack (sites L v)

theorem diagram_cost (L : List Lattice) (v : Shift) : (diagram L v).cost ≤ L.length := by
  simpa only [diagram, sites, List.length_map] using pack_cost (sites L v)

theorem invisible (L : List Lattice) (h : L.length ≤ 31) (v : Shift) :
    (diagram L v).sum false = (diagram L v).sum true :=
  (diagram L v).invisible ((diagram_cost L v).trans h)

theorem sites_origin : sites points 0 = slots.map (fun s => readAt s (active s)) := by
  have h (s : Slot) : readSite 0 (active s) = readAt s (active s) :=
    readSite_on (s := s) (v := 0) (w := active s) (add_zero (layer s))
  simp only [sites, points, List.map_map, Function.comp_def, lift_spec, h]

private theorem diagram_ext {u v : Diagram} (a : ∀ i, u.a i = v.a i)
    (b : ∀ i, u.b i = v.b i) (c : ∀ i, u.c i = v.c i) (d : u.d = v.d) : u = v := by
  cases u
  cases v
  rw [Diagram.mk.injEq]
  exact ⟨funext a, funext b, funext c, d⟩

/- At each concrete label the two projected hits reduce to the two entries
of Odd.twoHits, Binary.pairA or Binary.pairB, in that order. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_zero : diagram points 0 = designated := by
  rw [diagram, sites_origin]
  apply diagram_ext
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · rfl

private theorem prepend_cost (s : Site) (D : Diagram) :
    (prepend s D).cost ≤ D.cost + 1 := by
  cases s <;> simp only [prepend, Diagram.cost, Binary.cost, List.length_cons, cost_put] <;> omega

/-- Count hits with multiplicity before specializing to a list with distinct layers. -/
theorem count_bound (L : List Lattice) (v : Shift) :
    (diagram L v).cost ≤ (L.map (reduce 53)).countP (fun c => decide (c + v ∈ selector 53)) := by
  induction L with
  | nil => exact diagram_cost [] v
  | cons r L ih =>
    simp only [List.map_cons, List.countP_cons, decide_eq_true_eq]
    change (prepend (readSite v (activeAt r)) (diagram L v)).cost ≤ _
    by_cases h : reduce 53 r + v ∈ selector 53
    · rw [ite_eq_left h]
      exact (prepend_cost _ _).trans (Nat.add_le_add_right ih 1)
    · have hmiss : (activeAt r).1 + v ∉ selector 53 := by rw [activeAt_layer]; exact h
      rw [readSite_off hmiss, ite_eq_right h, Nat.add_zero]
      exact ih

theorem layer_bound (v : Shift) : (diagram points v).cost ≤ (overlap v).card := by
  have h := count_bound points v
  rw [points_layers, ← layers_nodup.card_eq_countP (P := fun c => c + v ∈ selector 53),
    layers_cover] at h
  exact h

def profile : Profile where
  query := diagram points
  exact_zero := exact_zero
  layer_bound := layer_bound

theorem gap : (∑ v, (diagram points v).sum false) - (∑ v, (diagram points v).sum true) = 1 :=
  profile.gap

theorem normalized_gap :
    ((∑ v, (diagram points v).sum false) - (∑ v, (diagram points v).sum true)) /
      (8 * (cellIndex : ℚ)) = 1 / 21169958059348859502998584912584000 :=
  profile.normalized_gap

end
end PairLab.Probe
