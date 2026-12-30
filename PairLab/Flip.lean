module

public import PairLab.Frame

@[expose] public section

/-!
Axis reflections on the active CRT coordinates and on the selector slots.
The finite check below concerns only the 32 integer codes and the eight
sign choices. The identities on lattice points hold for arbitrary integers.
-/

namespace PairLab.Physical
open Geometry
noncomputable section

/-- Physical axes in the coordinate order of CRT.regroup. Each odd
channel starts with its own axis, then lists the remaining axes in order. -/
def projectAxes (a b c : ℤ) : CRT.Active :=
  (![(a : ZMod 53), (b : ZMod 53), (c : ZMod 53)],
   ((a, b, c), (a, b), (a, c)),
   ((b, a, c), (b, a), (b, c)),
   ((c, a, b), (c, a), (c, b)),
   (CRT.toBit (a : ZMod 2), CRT.toBit (b : ZMod 2), CRT.toBit (c : ZMod 2)),
   a, b, c, a)

theorem active_axes (r : Lattice) :
    Probe.activeAt r = projectAxes (r 0) (r 1) (r 2) := by
  simp only [Probe.activeAt, CRT.coordinates, Equiv.trans_apply, CRT.split_integer]
  rfl

private theorem cast_negIf (m : ℕ) (x : Bool) (a : ℤ) :
    ((negIf x a : ℤ) : ZMod m) = negIf x (a : ZMod m) := by
  cases x <;> simp [negIf]

private theorem binary_negIf (x : Bool) (a : ZMod 2) : negIf x a = a := by
  cases x
  · rfl
  · exact ZMod.neg_eq_self_mod_two a

/-- Every scalar follows its physical axis, with unchanged parity bits. -/
theorem active_flip (x y z : Bool) (r : Lattice) :
    Probe.activeAt (flip x y z r) = flipActive x y z (Probe.activeAt r) := by
  rw [active_axes, active_axes]
  change projectAxes (negIf x (r 0)) (negIf y (r 1)) (negIf z (r 2)) = _
  simp only [projectAxes, cast_negIf, binary_negIf]
  rfl

/-- The sign on the distinguished axis selects the member of each
antipodal pair. All the binary selector layers lie on the first axis. -/
def swapSlot (x y z : Bool) (s : Probe.Slot) : Probe.Slot :=
  (s.1,
   ![swap x y z s.2.1, swap y x z s.2.1, swap z x y s.2.1, s.2.1] s.1,
   xor (![x, y, z, x] s.1) s.2.2)

private def flipTriple (x y z : Bool) (p : Triple) : Triple :=
  (negIf x p.1, negIf y p.2.1, negIf z p.2.2)

set_option maxHeartbeats 2000000 in
private theorem code_flip_table :
    ∀ x y z : Bool, ∀ q i : Fin 4, ∀ b : Bool,
      flipTriple x y z (Probe.code (q, i, b)) =
        Probe.code (swapSlot x y z (q, i, b)) := by decide

private theorem code_flip (x y z : Bool) (s : Probe.Slot) :
    flipTriple x y z (Probe.code s) = Probe.code (swapSlot x y z s) :=
  code_flip_table x y z s.1 s.2.1 s.2.2

theorem layer_flip (x y z : Bool) (s : Probe.Slot) :
    flipLayer x y z (Probe.layer s) = Probe.layer (swapSlot x y z s) := by
  unfold Probe.layer
  rw [← code_flip]
  funext k
  fin_cases k
  · exact (cast_negIf 53 x (Probe.code s).1).symm
  · exact (cast_negIf 53 y (Probe.code s).2.1).symm
  · exact (cast_negIf 53 z (Probe.code s).2.2).symm

private theorem unflipResidue (x : Bool) (a : ZMod 53) :
    negIf x (negIf x a) = a := by
  cases x <;> simp [negIf]

theorem flipLayer_twice (x y z : Bool) (v : Shift) :
    flipLayer x y z (flipLayer x y z v) = v := by
  funext k
  fin_cases k
  · exact unflipResidue x (v 0)
  · exact unflipResidue y (v 1)
  · exact unflipResidue z (v 2)

theorem off_flip (x y z : Bool) (v : Shift) (h : v ∉ selector 53) :
    flipLayer x y z v ∉ selector 53 := by
  intro hv
  obtain ⟨s, hs⟩ := (Probe.mem_selector_iff _).mp hv
  apply h
  rw [← flipLayer_twice x y z v, ← hs, layer_flip]
  exact Probe.layer_mem _

end
end PairLab.Physical
