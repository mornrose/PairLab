module

public import PairLab.Flip

@[expose] public section

/-!
The translation variables of a sample act by addition on the underlying
lattice point. The destination layer decides which label is read.
-/
namespace PairLab.Physical
open Geometry
noncomputable section

def addBin (u v : CRT.Fourth) : CRT.Fourth :=
  ((xor u.1.1 v.1.1, xor u.1.2.1 v.1.2.1, xor u.1.2.2 v.1.2.2), u.2 + v.2)

def addActive (u v : CRT.Active) : CRT.Active :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1,
   u.2.2.2.1 + v.2.2.2.1, addBin u.2.2.2.2 v.2.2.2.2)

private theorem toBit_add :
    ∀ a b : ZMod 2, CRT.toBit (a + b) = xor (CRT.toBit a) (CRT.toBit b) := by decide

theorem activeAt_add (r s : Lattice) :
    Probe.activeAt (r + s) = addActive (Probe.activeAt r) (Probe.activeAt s) := by
  simp only [active_axes, Pi.add_apply, projectAxes, Int.cast_add, toBit_add]
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

/-! The common offset belongs to the translation argument on the left
and is retained at zero translation on the right. -/
private theorem shift_common {p : ℕ} (a : Odd.I → ZMod p) (i : Odd.I)
    (u v : Odd.Common p) :
    Odd.translated a v i + Odd.translated (fun _ => 0) u i =
      Odd.translated a 0 i + Odd.translated (fun _ => 0) (u + v) i := by
  fin_cases i <;> simp [Odd.translated] <;> abel

private theorem shift_private {l r : ℕ} (i : Odd.I) (u v : Odd.PairInputs l r) :
    Odd.privateForms v i + Odd.privateForms u i =
      Odd.privateForms (0 : Odd.PairInputs l r) i + Odd.privateForms (u + v) i := by
  have plus {m : ℕ} (a b c d : ZMod m) :
      (c + d) + (a + b) = (0 + 0) + ((a + c) + (b + d)) := by abel
  have minus {m : ℕ} (a b c d : ZMod m) :
      (c - d) + (a - b) = (0 - 0) + ((a + c) - (b + d)) := by abel
  fin_cases i
  · exact plus u.1.1 u.1.2 v.1.1 v.1.2
  · exact minus u.1.1 u.1.2 v.1.1 v.1.2
  · exact plus u.2.1 u.2.2 v.2.1 v.2.2
  · exact minus u.2.1 u.2.2 v.2.1 v.2.2

private theorem shift_odd {p l r : ℕ} (i : Odd.I) (x y z : Bool)
    (u v : CRT.Channel p l r) :
    oddSiteValue i (Probe.oddPair u i) x y z v =
      oddSiteValue i (Probe.oddPair (u + v) i) x y z (0 : CRT.Channel p l r) := by
  simp only [oddSiteValue, Probe.oddPair, Odd.occupation, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_add, Prod.snd_add, shift_private i u.2 v.2,
    shift_common (reflectOffsets x y z (Odd.target p)) i u.1 v.1]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem shift_one {m : ℕ} (x a b : Bool) (u v : ZMod m) :
    Binary.oneCode m (xor (xor x b) a) (v + u) =
      Binary.oneCode m (xor (xor x false) (xor a b)) (0 + (u + v)) := by
  have h : ∀ s t r : Bool, xor (xor s r) t = xor (xor s false) (xor t r) := by decide
  rw [h x a b, zero_add, add_comm v u]

private theorem shift_four (δ a b c d e f : Bool) (u v : ZMod 43) :
    Binary.twoCode 43 (xor (bit δ d e f) (bit false a b c)) (v + u) =
      Binary.twoCode 43 (xor (bit δ false false false)
        (bit false (xor a d) (xor b e) (xor c f))) (0 + (u + v)) := by
  have h : ∀ g i j k l m n : Bool, xor (bit g l m n) (bit false i j k) =
      xor (bit g false false false) (bit false (xor i l) (xor j m) (xor k n)) := by decide
  rw [h δ a b c d e f, zero_add, add_comm v u]

private theorem shift_binary (i : Odd.I) (δ x y z : Bool) (u : CRT.Fourth) (w : CRT.Active) :
    siteValue (Probe.binarySite u i) x y z δ w =
      siteValue (Probe.binarySite (addBin u w.2.2.2.2) i) x y z δ origin := by
  rcases u with ⟨⟨a, b, c⟩, j, k, l, m⟩
  let v := w.2.2.2.2
  fin_cases i
  · exact shift_one x a v.1.1 j v.2.1
  · exact shift_one y b v.1.2.1 k v.2.2.1
  · exact shift_one z c v.1.2.2 l v.2.2.2.1
  · exact shift_four δ a b c v.1.1 v.1.2.1 v.1.2.2 m v.2.2.2.2

private theorem shift_readAt (slot : Probe.Slot) (δ x y z : Bool) (u w : CRT.Active) :
    siteValue (Probe.readAt slot u) x y z δ w =
      siteValue (Probe.readAt slot (addActive u w)) x y z δ origin := by
  rcases slot with ⟨q, i, t⟩
  fin_cases q
  · exact shift_odd i x y z u.2.1 w.2.1
  · exact shift_odd i y x z u.2.2.1 w.2.2.1
  · exact shift_odd i z x y u.2.2.2.1 w.2.2.2.1
  · exact shift_binary i δ x y z u.2.2.2.2 w

theorem shift_readSite (δ x y z : Bool) (u w : CRT.Active) :
    siteValue (Probe.readSite w.1 u) x y z δ w = atOrigin δ x y z (addActive u w) := by
  have hl : (addActive u w).1 + 0 = u.1 + w.1 := add_zero _
  unfold atOrigin Probe.readSite
  rw [hl]
  by_cases hc : u.1 + w.1 ∈ selector 53
  · simp only [ite_eq_left hc]
    exact shift_readAt _ δ x y z u w
  · simp only [ite_eq_right hc]
    rfl

theorem translation (δ x y z : Bool) (s r : Lattice) :
    Lower.obs δ (x, y, z, CRT.reducePoint s) r =
      atOrigin δ x y z (Probe.activeAt (r + s)) := by
  rw [activeAt_add]
  exact shift_readSite δ x y z (Probe.activeAt r) (Probe.activeAt s)

end
end PairLab.Physical
