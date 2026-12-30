module

public import PairLab.Counts

@[expose] public section

/-!
The ordered 32-site probe realizes exactly eight anchored lists on the parent
lattice. All translations disappear after subtracting the first point.
The same two entries of the probe distinguish every coordinate sign.
-/

namespace PairLab.Witness
open Geometry Physical
noncomputable section

def pts (i : Fin 32) : Lattice :=
  Probe.points.get (Fin.cast Probe.points_length.symm i)

theorem ofFn_pts : List.ofFn pts = Probe.points := by
  apply List.ext_getElem (by rw [List.length_ofFn, Probe.points_length])
  intro i hi _
  rw [List.getElem_ofFn]
  rfl

theorem pts_injective : Function.Injective pts := by
  intro i j h
  unfold pts at h
  exact Fin.ext (congrArg Fin.val (Probe.points_nodup.injective_get h))

theorem pts_vary : ∀ k, ∃ i j, pts i k ≠ pts j k := by
  obtain ⟨r, hr, t, ht, h⟩ := Probe.axes_vary
  rw [← ofFn_pts, List.mem_ofFn] at hr ht
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := ht
  exact fun k => ⟨i, j, h k⟩

abbrev Signs3 := Bool × Bool × Bool

def pose (s : Signs3) (i : Fin 32) : Lattice :=
  flip s.1 s.2.1 s.2.2 (pts i)

theorem ofFn_pose (s : Signs3) :
    List.ofFn (pose s) = Probe.points.map (flip s.1 s.2.1 s.2.2) := by
  rw [← ofFn_pts, List.map_ofFn]
  rfl

theorem pose_injective (s : Signs3) : Function.Injective (pose s) :=
  (flip_twice s.1 s.2.1 s.2.2).injective.comp pts_injective

private def signVector (s : Signs3) : Lattice :=
  ![negIf s.1 1, negIf s.2.1 1, negIf s.2.2 1]

private theorem signs_vector {e : Lattice} (he : Signs e) : ∃ s, e = signVector s := by
  have axis (k : Fin 3) : ∃ b : Bool, e k = negIf b 1 := by
    rcases he k with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨a, ha⟩ := axis 0
  obtain ⟨b, hb⟩ := axis 1
  obtain ⟨c, hc⟩ := axis 2
  refine ⟨(a, b, c), ?_⟩
  funext k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

private theorem signVector_injective : Function.Injective signVector := by
  have one : Function.Injective (fun b => negIf b (1 : ℤ)) := by
    intro a b
    cases a <;> cases b <;> simp [negIf]
  intro s t h
  exact Prod.ext (one (congrFun h 0)) (Prod.ext (one (congrFun h 1)) (one (congrFun h 2)))

private theorem pose_mul (s : Signs3) (i : Fin 32) : pose s i = signVector s * pts i := by
  have axis (b : Bool) (a : ℤ) : negIf b a = negIf b 1 * a := by
    cases b <;> simp [negIf]
  funext k
  fin_cases k
  · exact axis s.1 (pts i 0)
  · exact axis s.2.1 (pts i 1)
  · exact axis s.2.2 (pts i 2)

/-- A distance table matches precisely when the anchored points have one
of the eight possible orientations. The labels are kept in their given order. -/
theorem table_iff_pose (x : Fin 32 → Lattice) :
    (∀ i j, sqLength crystalGram (embed (x i - x j)) =
      sqLength crystalGram (embed (pts i - pts j))) ↔
    ∃ s : Signs3, ∀ i, x i - x 0 = pose s i - pose s 0 := by
  constructor
  · intro h
    obtain ⟨e, t, he, hx⟩ := table_rigidity crystalGram_independent pts x
      (fun i j => (h i j).symm)
    obtain ⟨s, rfl⟩ := signs_vector he
    have ht (j : Fin 32) : x j = pose s j + t := by
      rw [pose_mul]
      exact funext (hx j)
    refine ⟨s, ?_⟩
    intro i
    rw [ht i, ht 0, add_sub_add_right_eq_sub]
  · rintro ⟨s, hs⟩ i j
    have h : x i - x j = pose s i - pose s j := by
      simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) (hs i) (hs j)
    rw [h]
    exact flip_isometry s.1 s.2.1 s.2.2 (pts i) (pts j)

private theorem action_of_pose {x : Fin 32 → Lattice} {s : Signs3}
    (hs : ∀ i, x i - x 0 = pose s i - pose s 0) :
    ∀ i k, x i k = signVector s k * pts i k + (x 0 - pose s 0) k := by
  intro i
  have h : x i = pose s i + (x 0 - pose s 0) := by
    rw [sub_eq_iff_eq_add.mp (hs i)]
    abel
  rw [pose_mul s i] at h
  exact congrFun h

theorem pose_unique {x : Fin 32 → Lattice} {s t : Signs3}
    (hs : ∀ i, x i - x 0 = pose s i - pose s 0)
    (ht : ∀ i, x i - x 0 = pose t i - pose t 0) : s = t := by
  apply signVector_injective
  exact (table_action_unique (x := pts) (y := x) pts_vary
    (action_of_pose hs) (action_of_pose ht)).1

theorem anchored_injective :
    Function.Injective (fun s : Signs3 => fun i => pose s i - pose s 0) := by
  intro s t h
  exact pose_unique (x := pose s) (s := s) (t := t) (fun _ => rfl) (congrFun h)

theorem table_iff_unique_pose (x : Fin 32 → Lattice) :
    (∀ i j, sqLength crystalGram (embed (x i - x j)) =
      sqLength crystalGram (embed (pts i - pts j))) ↔
    ∃! s : Signs3, ∀ i, x i - x 0 = pose s i - pose s 0 := by
  rw [table_iff_pose]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs, fun _ ht => pose_unique ht hs⟩, fun h => h.exists⟩

theorem exact_pose_count_gap (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) :
    (∑ s : Signs3, copies false rep (List.ofFn (pose s))) =
    (∑ s : Signs3, copies true rep (List.ofFn (pose s))) + 1 := by
  simp only [Signs3, Fintype.sum_prod_type, ofFn_pose]
  exact exact_count_gap rep right

end
end PairLab.Witness
