module

public import PairLab.Combined

@[expose] public section

/-!
The action of the eight coordinate sign changes after fixing the selector shift.
Slots 0,1 are the first pair of private readings; 2,3 the second.
No absolute positions are enumerated in these identities.
-/
namespace PairLab
noncomputable section

/-- A reflection negates all four shifts along its common axis and independently
permutes each of the two pairs according to the sign of that pair of axes. -/
def reflectOffsets {p : ℕ} (x y z : Bool) (a : Odd.I → ZMod p) : Odd.I → ZMod p :=
  let v := ![if xor x y then a 1 else a 0, if xor x y then a 0 else a 1,
             if xor x z then a 3 else a 2, if xor x z then a 2 else a 3]
  fun i => if x then -(v i) else v i

theorem reflect_charge {p : ℕ} (x y z : Bool) (a : Odd.I → ZMod p) :
    Odd.charge (reflectOffsets x y z a) = (if x then -(Odd.charge a) else Odd.charge a) := by
  cases x <;> cases y <;> cases z <;> simp [reflectOffsets, Odd.charge] <;> abel

theorem reflect_target (p : ℕ) (x y z : Bool) :
    Odd.charge (reflectOffsets x y z (Odd.target p)) = residueSign p x := by
  rw [reflect_charge, Odd.charge_target]
  rfl

def oddRaw {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (h : Packet p l r) (x y z : Bool) : ℚ :=
  Odd.linearMoment (Odd.codes p (Odd.moduli l r)) h (reflectOffsets x y z (Odd.target p))

theorem raw_eq {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (hp : _root_.Odd p) (hl : _root_.Odd l) (hr : _root_.Odd r)
    (h : Packet p l r) (x y z : Bool) :
    oddRaw h x y z = oddRead h x := by
  unfold oddRaw oddRead
  rw [Odd.linearMoment_eq hp hl hr, reflect_target]

def binaryRaw (h : Last) (x y z d : Bool) : ℚ :=
  Binary.translate
    (Binary.response (Binary.oneCode 31) h.first)
    (Binary.response (Binary.oneCode 37) h.second)
    (Binary.response (Binary.oneCode 41) h.third)
    (Binary.response (Binary.twoCode 43) h.fourth)
    x y z d

/-- Sum in physical axes after the spatial shift and reflection offsets
have been converted into per-label displacements. The individual odd
sums are over three common and two pairs of private translation variables. -/
def raw (h : Diagram) (d : Bool) : ℚ :=
  ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
    oddRaw h.a x y z * oddRaw h.b y x z * oddRaw h.c z x y *
    binaryRaw h.d x y z d

theorem raw_reduction (h : Diagram) (d : Bool) :
    raw h d = h.sum d := by
  unfold raw Diagram.sum mix
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  rw [raw_eq (p:=3) (l:=11) (r:=13) ⟨1,rfl⟩ ⟨5,rfl⟩ ⟨6,rfl⟩,
      raw_eq (p:=5) (l:=17) (r:=19) ⟨2,rfl⟩ ⟨8,rfl⟩ ⟨9,rfl⟩,
      raw_eq (p:=7) (l:=23) (r:=29) ⟨3,rfl⟩ ⟨11,rfl⟩ ⟨14,rfl⟩,
      binaryRaw, Binary.translate_eq]
  rfl

theorem raw_invisible (h : Diagram) (hc : h.cost ≤ 31) :
    raw h false = raw h true := by
  rw [raw_reduction, raw_reduction, h.invisible hc]

theorem raw_gap : raw designated false - raw designated true = 1 := by
  rw [raw_reduction, raw_reduction, designated_gap]

/-- Incongruence of the two effective charge vectors under signed permutations
of the two pairs and translations already reduced to the charge action. -/
theorem no_sign_registration (x y z : Bool) :
    ¬ (residueSign 3 x = 1 ∧ residueSign 5 y = 1 ∧ residueSign 7 z = 1 ∧
       bit true x y z = false) := by
  cases x <;> cases y <;> cases z <;> decide

end
end PairLab
