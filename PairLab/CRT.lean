module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
The rectangular cell used in the 32-site construction.
Each axis retains just the moduli read on that axis. The equivalence below
reindexes its uniform sum by the selector and the four independent channels.
This computes the index of the specified periods without asserting minimality.
-/

namespace PairLab.CRT
noncomputable section

abbrev commonPeriod : ℕ := (53 * 2) * (3 * (5 * 7))
abbrev periodX : ℕ := commonPeriod * (((11 * 13) * (17 * 23)) * (31 * 43))
abbrev periodY : ℕ := commonPeriod * (((11 * 17) * (19 * 29)) * 37)
abbrev periodZ : ℕ := commonPeriod * (((13 * 19) * (23 * 29)) * 41)

theorem periods :
    periodX = 829541482770 ∧ periodY = 42431666970 ∧ periodZ = 75179911170 := by
  decide

theorem period_product :
    periodX * periodY * periodZ = 2646244757418607437874823114073000 := by
  decide

theorem period_factorization :
    periodX * periodY * periodZ =
      (2 * 53 * (3 * 5 * 7)) ^ 3 * (11 * 13 * 17 * 19 * 23 * 29) ^ 2 * 31 * 37 * 41 * 43 := by
  decide

abbrev Cell := ZMod periodX × ZMod periodY × ZMod periodZ

theorem card_cell : Fintype.card Cell = 2646244757418607437874823114073000 := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← mul_assoc]
  exact period_product

/-! Keep the CRT as a ring equivalence until the axes have been split.
Consequently each component really is the reduction of the input integer. -/

def combine {m n : ℕ} {A B : Type} [CommRing A] [CommRing B]
    (a : ZMod m ≃+* A) (b : ZMod n ≃+* B) (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* A × B :=
  (ZMod.chineseRemainder h).trans (RingEquiv.prodCongr a b)

def pair (m n : ℕ) (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h

def single (m : ℕ) : ZMod m ≃+* ZMod m := RingEquiv.refl _

abbrev Shared := (ZMod 53 × ZMod 2) × ZMod 3 × ZMod 5 × ZMod 7
abbrev AxisX := Shared × ((ZMod 11 × ZMod 13) × ZMod 17 × ZMod 23) × ZMod 31 × ZMod 43
abbrev AxisY := Shared × ((ZMod 11 × ZMod 17) × ZMod 19 × ZMod 29) × ZMod 37
abbrev AxisZ := Shared × ((ZMod 13 × ZMod 19) × ZMod 23 × ZMod 29) × ZMod 41

def shared : ZMod commonPeriod ≃+* Shared :=
  combine (pair 53 2 (by decide))
    (combine (single 3) (pair 5 7 (by decide)) (by decide)) (by decide)

def axisX : ZMod periodX ≃+* AxisX :=
  combine shared (combine
    (combine (pair 11 13 (by decide)) (pair 17 23 (by decide)) (by decide))
    (pair 31 43 (by decide)) (by decide)) (by decide)

def axisY : ZMod periodY ≃+* AxisY :=
  combine shared (combine
    (combine (pair 11 17 (by decide)) (pair 19 29 (by decide)) (by decide))
    (single 37) (by decide)) (by decide)

def axisZ : ZMod periodZ ≃+* AxisZ :=
  combine shared (combine
    (combine (pair 13 19 (by decide)) (pair 23 29 (by decide)) (by decide))
    (single 41) (by decide)) (by decide)

abbrev ByAxis := AxisX × AxisY × AxisZ

def splitAxes : Cell ≃ ByAxis :=
  axisX.toEquiv.prodCongr (axisY.toEquiv.prodCongr axisZ.toEquiv)

def reducePoint (r : Fin 3 → ℤ) : Cell := (r 0, r 1, r 2)

theorem split_integer (r : Fin 3 → ℤ) :
    splitAxes (reducePoint r) = ((r 0 : AxisX), (r 1 : AxisY), (r 2 : AxisZ)) := by
  change (axisX (r 0), axisY (r 1), axisZ (r 2)) = _
  rw [map_intCast, map_intCast, map_intCast]

theorem reduce_surjective : Function.Surjective reducePoint := by
  rintro ⟨x, y, z⟩
  refine ⟨![(x.val : ℤ), (y.val : ℤ), (z.val : ℤ)], ?_⟩
  change (((x.val : ℤ) : ZMod periodX), ((y.val : ℤ) : ZMod periodY),
    ((z.val : ℤ) : ZMod periodZ)) = (x, y, z)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! The first coordinate in each odd triple is its distinguished axis i.
The other axes occur in increasing order, as in Odd.translated. Each private
pair also starts with axis i, so its two readings are the sum and difference. -/

abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Channel (p m n : ℕ) :=
  Triple p × (ZMod m × ZMod m) × (ZMod n × ZMod n)
abbrev First := Channel 3 11 13
abbrev Second := Channel 5 17 19
abbrev Third := Channel 7 23 29
abbrev Aux := ZMod 31 × ZMod 37 × ZMod 41 × ZMod 43
abbrev Raw := Triple 53 × First × Second × Third × Triple 2 × Aux

/-- A permutation of the 31 active scalar coordinates. -/
def regroup : ByAxis ≃ Raw where
  toFun
    | ((((sx, dx), ax, bx, cx), ((x11, x13), x17, x23), t1, t4),
       (((sy, dy), ay, by₂, cy), ((y11, y17), y19, y29), t2),
       (((sz, dz), az, bz, cz), ((z13, z19), z23, z29), t3)) =>
      ((sx, sy, sz),
       ((ax, ay, az), (x11, y11), (x13, z13)),
       ((by₂, bx, bz), (y17, x17), (y19, z19)),
       ((cz, cx, cy), (z23, x23), (z29, y29)),
       (dx, dy, dz), t1, t2, t3, t4)
  invFun
    | ((sx, sy, sz),
       ((ax, ay, az), (x11, y11), (x13, z13)),
       ((by₂, bx, bz), (y17, x17), (y19, z19)),
       ((cz, cx, cy), (z23, x23), (z29, y29)),
       (dx, dy, dz), t1, t2, t3, t4) =>
      ((((sx, dx), ax, bx, cx), ((x11, x13), x17, x23), t1, t4),
       (((sy, dy), ay, by₂, cy), ((y11, y17), y19, y29), t2),
       (((sz, dz), az, bz, cz), ((z13, z19), z23, z29), t3))
  left_inv := by
    rintro ⟨⟨⟨⟨_, _⟩, _, _, _⟩, ⟨⟨_, _⟩, _, _⟩, _, _⟩,
      ⟨⟨⟨_, _⟩, _, _, _⟩, ⟨⟨_, _⟩, _, _⟩, _⟩,
      ⟨⟨⟨_, _⟩, _, _, _⟩, ⟨⟨_, _⟩, _, _⟩, _⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, ⟨_, _⟩, _, _⟩, ⟨⟨_, _, _⟩, ⟨_, _⟩, _, _⟩,
      ⟨⟨_, _, _⟩, ⟨_, _⟩, _, _⟩, ⟨_, _, _⟩, _, _, _, _⟩
    rfl

abbrev Selector := Fin 3 → ZMod 53
abbrev Fourth := (Bool × Bool × Bool) × Aux
abbrev Active := Selector × First × Second × Third × Fourth

def selectorEquiv : Triple 53 ≃ Selector where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv := by intro v; rfl
  right_inv := by intro s; funext i; fin_cases i <;> rfl

def toBit : ZMod 2 ≃ Bool := (ZMod.finEquiv 2).toEquiv.symm.trans finTwoEquiv

def encode : Raw ≃ Active :=
  selectorEquiv.prodCongr ((Equiv.refl First).prodCongr ((Equiv.refl Second).prodCongr
    ((Equiv.refl Third).prodCongr
      ((toBit.prodCongr (toBit.prodCongr toBit)).prodCongr (Equiv.refl Aux)))))

/-- Every assignment to the active variables has exactly one cell representative. -/
def coordinates : Cell ≃ Active := (splitAxes.trans regroup).trans encode

theorem lift_coordinates (u : Active) :
    ∃ r : Fin 3 → ℤ, coordinates (reducePoint r) = u := by
  obtain ⟨r, hr⟩ := reduce_surjective (coordinates.symm u)
  exact ⟨r, by rw [hr, Equiv.apply_symm_apply]⟩

theorem sum_coordinates {R : Type*} [AddCommMonoid R] (f : Active → R) :
    (∑ z : Cell, f (coordinates z)) = ∑ u : Active, f u :=
  Equiv.sum_comp coordinates f

private theorem product_sum {S A B C D R : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Semiring R]
    (f : S → A → R) (g : S → B → R) (h : S → C → R) (k : S → D → R) :
    (∑ u : S × A × B × C × D,
      f u.1 u.2.1 * g u.1 u.2.2.1 * h u.1 u.2.2.2.1 * k u.1 u.2.2.2.2) =
    ∑ s, (∑ a, f s a) * (∑ b, g s b) * (∑ c, h s c) * (∑ d, k s d) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The unnormalized conditional independence identity. All four functions
may depend on the same selector translation. -/
theorem sum_by_selector {R : Type*} [Semiring R]
    (f : Selector → First → R) (g : Selector → Second → R)
    (h : Selector → Third → R) (k : Selector → Fourth → R) :
    (∑ z : Cell,
      let u := coordinates z
      f u.1 u.2.1 * g u.1 u.2.2.1 * h u.1 u.2.2.2.1 * k u.1 u.2.2.2.2) =
    ∑ s, (∑ a, f s a) * (∑ b, g s b) * (∑ c, h s c) * (∑ d, k s d) :=
  (sum_coordinates (fun u =>
    f u.1 u.2.1 * g u.1 u.2.2.1 * h u.1 u.2.2.2.1 * k u.1 u.2.2.2.2)).trans
      (product_sum f g h k)

end
end PairLab.CRT
