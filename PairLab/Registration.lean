module

public import PairLab.Frame

@[expose] public section

/-! A distance-preserving bijection between occupied sites would permute the
translation and reflection samples. This uses the ordered distance table
directly and requires neither a minimal period nor a density estimate. -/

namespace PairLab.Physical
open Geometry
noncomputable section

abbrev Occupied (δ : Bool) := {r : Lattice // pattern δ r = 1}

private theorem cancel_xor (a x : Bool) : xor a (xor a x) = x := by
  cases a <;> cases x <;> rfl

/-- A sample translates *before* reflecting. Pull the extra translation
back through the composed reflection when changing sample coordinates. -/
private def reframe (a b c : Bool) (t : Lattice) : Sample ≃ Sample where
  toFun
    | (x, y, z, w) => (xor a x, xor b y, xor c z,
        w + CRT.reducePoint (flip (xor a x) (xor b y) (xor c z) t))
  invFun
    | (x, y, z, w) => (xor a x, xor b y, xor c z, w - CRT.reducePoint (flip x y z t))
  left_inv := by
    rintro ⟨x, y, z, w⟩
    simp only [cancel_xor, add_sub_cancel_right]
  right_inv := by
    rintro ⟨x, y, z, w⟩
    simp only [cancel_xor, sub_add_cancel]

private theorem reframe_apply (a b c x y z : Bool) (t s : Lattice) :
    reframe a b c t (x, y, z, CRT.reducePoint s) =
      (xor a x, xor b y, xor c z,
        CRT.reducePoint (s + flip (xor a x) (xor b y) (xor c z) t)) := by
  have red (u : Lattice) : CRT.reducePoint (s + u) = CRT.reducePoint s + CRT.reducePoint u := by
    simp only [CRT.reducePoint, Pi.add_apply, Int.cast_add, Prod.mk_add_mk]
  rw [red]
  rfl

private theorem frame_axis (a x : Bool) (r t : ℤ) :
    negIf (xor a x) (r + negIf (xor a x) t) = negIf a (negIf x r) + t := by
  cases a <;> cases x <;> simp [negIf] <;> omega

private theorem frame_action (a b c x y z : Bool) (r t : Lattice) :
    flip (xor a x) (xor b y) (xor c z) (r + flip (xor a x) (xor b y) (xor c z) t) =
      flip a b c (flip x y z r) + t := by
  funext i
  fin_cases i
  · exact frame_axis a x (r 0) (t 0)
  · exact frame_axis b y (r 1) (t 1)
  · exact frame_axis c z (r 2) (t 2)

theorem relabel_of_registration (h : SpatialAction) (a b c : Bool) (t : Lattice)
    (reg : ∀ r, pattern false r = pattern true (flip a b c r + t)) :
    Orbit.Relabels Lower.obs := by
  refine ⟨reframe a b c t, ?_⟩
  rintro ⟨x, y, z, w⟩ r
  obtain ⟨s, rfl⟩ := CRT.reduce_surjective w
  rw [reframe_apply, h false x y z s r, h true _ _ _ _ r, reg, ← add_assoc, frame_action]

private theorem signs_as_flip {e : Lattice} (he : Signs e) :
    ∃ a b c : Bool, ∀ r : Lattice, e * r = flip a b c r := by
  have axis (i : Fin 3) : ∃ x : Bool, ∀ v : ℤ, e i * v = negIf x v := by
    rcases he i with hi | hi
    · exact ⟨false, by intro v; simp [hi, negIf]⟩
    · exact ⟨true, by intro v; simp [hi, negIf]⟩
  obtain ⟨a, ha⟩ := axis 0
  obtain ⟨b, hb⟩ := axis 1
  obtain ⟨c, hc⟩ := axis 2
  refine ⟨a, b, c, ?_⟩
  intro r
  funext i
  fin_cases i
  · exact ha (r 0)
  · exact hb (r 1)
  · exact hc (r 2)

private theorem register_pattern (f : Occupied false ≃ Occupied true)
    (e t : Lattice) (he : Signs e) (hf : ∀ u, (f u).val = e * u.val + t) (r : Lattice) :
    pattern false r = pattern true (e * r + t) := by
  have undo (v : Lattice) : e * (e * v) = v := by
    funext i
    rcases he i with hi | hi <;> simp [hi]
  have iff_one : pattern false r = 1 ↔ pattern true (e * r + t) = 1 := by
    constructor
    · intro hr
      have hy := (f ⟨r, hr⟩).property
      rw [hf] at hy
      exact hy
    · intro hr
      obtain ⟨u, hu⟩ := f.surjective ⟨e * r + t, hr⟩
      have eq : e * u.val + t = e * r + t := (hf u).symm.trans (congrArg Subtype.val hu)
      have hv : u.val = r := by
        simpa only [undo] using congrArg (fun v => e * v) (add_right_cancel eq)
      exact hv ▸ u.property
  have binary (δ : Bool) (v : Lattice) : pattern δ v = 0 ∨ pattern δ v = 1 :=
    siteValue_binary (Probe.readSite 0 (Probe.activeAt v)) false false false δ origin
  rcases binary false r with hx | hx <;> rcases binary true (e * r + t) with hy | hy <;>
    simp [hx, hy] at iff_one ⊢

/-- Even a bijection preserving only pairwise squared distances on the two
occupied subsets contradicts the measured discrepancy at order 32. -/
theorem not_congruent (h : SpatialAction) :
    ¬ ∃ f : Occupied false ≃ Occupied true, ∀ u v : Occupied false,
      sqLength crystalGram (embed (u.val - v.val)) =
        sqLength crystalGram (embed ((f u).val - (f v).val)) := by
  rintro ⟨f, hd⟩
  obtain ⟨e, t, he, hf⟩ := table_rigidity crystalGram_independent
    (fun u : Occupied false => u.val) (fun u => (f u).val) hd
  obtain ⟨a, b, c, hs⟩ := signs_as_flip he
  apply Lower.no_relabel
  apply relabel_of_registration h a b c t
  intro r
  rw [← hs]
  exact register_pattern f e t he (fun u => funext (hf u)) r

end
end PairLab.Physical
