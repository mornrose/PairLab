module

public import PairLab.Lower

@[expose] public section

namespace PairLab.Physical
open Geometry
noncomputable section

def negIf {A : Type} [Neg A] (x : Bool) (a : A) : A := if x then -a else a

def flip (x y z : Bool) (r : Lattice) : Lattice :=
  ![negIf x (r 0), negIf y (r 1), negIf z (r 2)]

def flipOdd {p l r : ℕ} (x y z : Bool) (u : CRT.Channel p l r) : CRT.Channel p l r :=
  ((negIf x u.1.1, negIf y u.1.2.1, negIf z u.1.2.2),
    (negIf x u.2.1.1, negIf y u.2.1.2), (negIf x u.2.2.1, negIf z u.2.2.2))

def flipBin (x y z : Bool) (w : CRT.Fourth) : CRT.Fourth :=
  (w.1, negIf x w.2.1, negIf y w.2.2.1, negIf z w.2.2.2.1, negIf x w.2.2.2.2)

def flipLayer (x y z : Bool) (s : Shift) : Shift :=
  ![negIf x (s 0), negIf y (s 1), negIf z (s 2)]

def flipActive (x y z : Bool) (w : CRT.Active) : CRT.Active :=
  (flipLayer x y z w.1, flipOdd x y z w.2.1, flipOdd y x z w.2.2.1,
   flipOdd z x y w.2.2.2.1, flipBin x y z w.2.2.2.2)

def swap (x y z : Bool) (i : Odd.I) : Odd.I :=
  ![if xor x y then 1 else 0, if xor x y then 0 else 1,
    if xor x z then 3 else 2, if xor x z then 2 else 3] i

def origin : CRT.Active := (0,0,0,0,Probe.blank)

def atOrigin (δ x y z : Bool) (w : CRT.Active) : ℚ :=
  siteValue (Probe.readSite 0 w) x y z δ origin

def pattern (δ : Bool) (r : Lattice) : ℚ :=
  atOrigin δ false false false (Probe.activeAt r)

def SpatialAction : Prop :=
  ∀ (δ x y z : Bool) (s r : Lattice),
    Lower.obs δ (x, y, z, CRT.reducePoint s) r = pattern δ (flip x y z (r + s))

end
end PairLab.Physical
