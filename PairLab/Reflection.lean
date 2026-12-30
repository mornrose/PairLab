module

public import PairLab.Flip

@[expose] public section

namespace PairLab.Physical
open Geometry
noncomputable section

private def checkPair {p m : ℕ} (u : ZMod p) (a : ZMod m) : ℚ :=
  if a = Odd.centered u then 1 else 0

private theorem checkPair_flip {p m : ℕ} [NeZero p] (hp : _root_.Odd p) (x : Bool)
    {u v : ZMod p} {a b : ZMod m} (h : v = negIf x u) (k : b = negIf x a) :
    checkPair u a = checkPair v b := by
  subst v; subst b
  cases x <;> simp [negIf, checkPair, Odd.centered_neg hp]

private theorem odd_zero {p m n : ℕ} (i : Odd.I) (u : CRT.Channel p m n) (x y z : Bool) :
    oddSiteValue i (Probe.oddPair u i) x y z (0 : CRT.Channel p m n) =
    checkPair (reflectOffsets x y z (Odd.target p) i + (Probe.oddPair u i).1)
      (Probe.oddPair u i).2 := by
  have hz : Odd.privateForms (0 : Odd.PairInputs m n) i = 0 := by
    fin_cases i
    · exact add_zero (0 : ZMod m)
    · exact sub_zero (0 : ZMod m)
    · exact add_zero (0 : ZMod n)
    · exact sub_zero (0 : ZMod n)
  have hm (a : Odd.I → ZMod p) : Odd.translated a 0 i = a i := by
    fin_cases i <;> simp [Odd.translated]
  simp only [oddSiteValue, Odd.occupation, Odd.codes, Prod.fst_zero, Prod.snd_zero, hz, hm, zero_add, checkPair]

private theorem private0 {m n : ℕ} (v : Odd.PairInputs m n) :
    Odd.privateForms v 0 = (v.1.1 + v.1.2 : ZMod m) := rfl

private theorem private1 {m n : ℕ} (v : Odd.PairInputs m n) :
    Odd.privateForms v 1 = (v.1.1 - v.1.2 : ZMod m) := rfl

private theorem private2 {m n : ℕ} (v : Odd.PairInputs m n) :
    Odd.privateForms v 2 = (v.2.1 + v.2.2 : ZMod n) := rfl

private theorem private3 {m n : ℕ} (v : Odd.PairInputs m n) :
    Odd.privateForms v 3 = (v.2.1 - v.2.2 : ZMod n) := rfl

set_option maxHeartbeats 1800000 in
theorem odd_flip {p m n : ℕ} [NeZero p] (hp : _root_.Odd p) (x y z : Bool)
    (i : Odd.I) (u : CRT.Channel p m n) :
    oddSiteValue i (Probe.oddPair u i) x y z (0 : CRT.Channel p m n) =
    oddSiteValue (swap x y z i) (Probe.oddPair (flipOdd x y z u) (swap x y z i))
      false false false (0 : CRT.Channel p m n) := by
  rw [odd_zero, odd_zero]
  cases x
  · fin_cases i <;> cases y <;> cases z <;> apply checkPair_flip hp false <;>
      simp [Probe.oddPair, flipOdd, negIf, swap, Odd.target, reflectOffsets, Odd.translated,
        private0, private1, private2, private3] <;> abel
  · fin_cases i <;> cases y <;> cases z <;> apply checkPair_flip hp true <;>
      simp [Probe.oddPair, flipOdd, negIf, swap, Odd.target, reflectOffsets, Odd.translated,
        private0, private1, private2, private3] <;> abel

private theorem one_flip (p : ℕ) (x a : Bool) (w : ZMod p) :
    Binary.oneCode p (xor x a) w = Binary.oneCode p a (negIf x w) := by
  cases x <;> cases a <;> simp [Binary.oneCode, negIf, neg_eq_iff_eq_neg]

private theorem two_flip (p : ℕ) (x a : Bool) (w : ZMod p) :
    Binary.twoCode p a w = Binary.twoCode p a (negIf x w) := by
  cases x <;> simp [Binary.twoCode, negIf, neg_eq_iff_eq_neg, add_comm]

theorem binary_flip (x y z δ : Bool) (i : Odd.I) (w : CRT.Fourth) :
    siteValue (Probe.binarySite w i) x y z δ origin =
    siteValue (Probe.binarySite (flipBin x y z w) i) false false false δ origin := by
  fin_cases i
  · simpa [Probe.binarySite, siteValue, origin, Probe.blank, flipBin] using
      one_flip 31 x w.1.1 w.2.1
  · simpa [Probe.binarySite, siteValue, origin, Probe.blank, flipBin] using
      one_flip 37 y w.1.2.1 w.2.2.1
  · simpa [Probe.binarySite, siteValue, origin, Probe.blank, flipBin] using
      one_flip 41 z w.1.2.2 w.2.2.2.1
  · simpa [Probe.binarySite, siteValue, origin, Probe.blank, flipBin, bit] using
      two_flip 43 x (bit δ w.1.1 w.1.2.1 w.1.2.2) w.2.2.2.2

theorem slot_flip (x y z δ : Bool) (s : Probe.Slot) (w : CRT.Active) :
    siteValue (Probe.readAt s w) x y z δ origin =
    siteValue (Probe.readAt (swapSlot x y z s) (flipActive x y z w))
      false false false δ origin := by
  obtain ⟨q, i, b⟩ := s
  fin_cases q
  · exact odd_flip (p := 3) ⟨1,rfl⟩ x y z i w.2.1
  · exact odd_flip (p := 5) ⟨2,rfl⟩ y x z i w.2.2.1
  · exact odd_flip (p := 7) ⟨3,rfl⟩ z x y i w.2.2.2.1
  · exact binary_flip x y z δ i w.2.2.2.2

theorem atOrigin_flip (δ x y z : Bool) (w : CRT.Active) :
    atOrigin δ x y z w = atOrigin δ false false false (flipActive x y z w) := by
  unfold atOrigin
  by_cases h : w.1 ∈ selector 53
  · obtain ⟨s, hs⟩ := (Probe.mem_selector_iff _).mp h
    have ht : (flipActive x y z w).1 + 0 = Probe.layer (swapSlot x y z s) := by
      rw [add_zero, ← layer_flip, hs]
      rfl
    rw [Probe.readSite_on ((add_zero w.1).trans hs.symm), Probe.readSite_on ht]
    exact slot_flip x y z δ s w
  · have ht : (flipActive x y z w).1 + 0 ∉ selector 53 := by
      rw [add_zero]
      exact off_flip x y z _ h
    rw [Probe.readSite_off (by simpa using h : w.1 + 0 ∉ selector 53),
      Probe.readSite_off ht]
    rfl

end
end PairLab.Physical
