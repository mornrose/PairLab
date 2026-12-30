module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Odd channel of the four-label construction

The coordinates in each list are the common and private shifts of the queried
sites of one label. Repeated hits are allowed. We sum over finite sets without
normalizing. All the fibers have the same cardinality by `changeCharge`.

The low-order statement `invisible` makes no injectivity or parity assumption on
the coding maps. Odd moduli enter only when obtaining these uniform inputs from
the linear forms in the construction.
-/

namespace PairLab.Odd

noncomputable section

abbrev I := Fin 4
abbrev Hits (p : ℕ) (q : I → ℕ) := (i : I) → List (ZMod p × ZMod (q i))
abbrev Private (q : I → ℕ) := (i : I) → ZMod (q i)

variable {p m : ℕ} {q : I → ℕ}

def cost (h : Hits p q) : ℕ := ∑ i, (h i).length

def charge (r : I → ZMod p) : ZMod p := r 0 + r 1 - r 2 - r 3

abbrev Fiber (D : ZMod p) := {r : I → ZMod p // charge r = D}

/-! ## Reindexing a fiber using just one coordinate -/

def adjust (i : I) (d : ZMod p) (r : I → ZMod p) (j : I) : ZMod p :=
  if j = i then r j + (if i = 0 ∨ i = 1 then d else -d) else r j

theorem charge_adjust (i : I) (d : ZMod p) (r : I → ZMod p) :
    charge (adjust i d r) = charge r + d := by
  fin_cases i <;> simp +decide [charge, adjust] <;> abel

def move (i : I) (D' : ZMod p) {D : ZMod p} (r : Fiber D) : Fiber D' :=
  ⟨adjust i (D' - D) r.val, by rw [charge_adjust, r.property]; abel⟩

theorem move_back (i : I) (D D' : ZMod p) (r : Fiber D) :
    move i D (move i D' r) = r := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hi : i = 0 ∨ i = 1 <;> simp [move, adjust, hi] <;> abel
  · simp [move, adjust, hj]

/-- Only the chosen label changes, even when the common modulus is even. -/
def changeCharge (i : I) (D D' : ZMod p) : Fiber D ≃ Fiber D' where
  toFun := move i D'
  invFun := move i D
  left_inv := move_back i D D'
  right_inv := move_back i D' D

theorem marginal [NeZero p] (i : I) (D D' : ZMod p) (f : (I → ZMod p) → ℚ)
    (hf : ∀ r s, (∀ j, j ≠ i → r j = s j) → f r = f s) :
    ∑ r : Fiber D, f r.val = ∑ r : Fiber D', f r.val := by
  apply Fintype.sum_equiv (changeCharge i D D')
  intro r
  apply hf
  intro j hj
  change r.val j = adjust i (D' - D) r.val j
  simp [adjust, hj]

/-! ## Occupation products and the private readings -/

def occupation (ι : ZMod p → ZMod m) (r : ZMod p) (x : ZMod m)
    (s : ZMod p × ZMod m) : ℚ :=
  if x + s.2 = ι (r + s.1) then 1 else 0

def labelProd (ι : ZMod p → ZMod m) (l : List (ZMod p × ZMod m))
    (r : ZMod p) (x : ZMod m) : ℚ :=
  (l.map (occupation ι r x)).prod

def labelSum [NeZero m] (ι : ZMod p → ZMod m) (l : List (ZMod p × ZMod m))
    (r : ZMod p) : ℚ :=
  ∑ x, labelProd ι l r x

/-- Exactly one private input, namely `ι (r + s.1) - s.2`, contributes. -/
theorem singleton_sum [NeZero m] (ι : ZMod p → ZMod m) (s : ZMod p × ZMod m)
    (r : ZMod p) : labelSum ι [s] r = 1 := by
  simp only [labelSum, labelProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, occupation, ← eq_sub_iff_add_eq]
  exact Fintype.sum_ite_eq' (ι (r + s.1) - s.2) (fun _ => (1 : ℚ))

theorem short_label [NeZero m] (ι : ZMod p → ZMod m) (l : List (ZMod p × ZMod m))
    (hl : l.length ≤ 1) (r r' : ZMod p) : labelSum ι l r = labelSum ι l r' := by
  cases l with
  | nil => rfl
  | cons s l =>
    cases l with
    | nil => rw [singleton_sum, singleton_sum]
    | cons t l => simp at hl

def weight (ι : (i : I) → ZMod p → ZMod (q i)) (h : Hits p q)
    (r : I → ZMod p) (x : Private q) : ℚ :=
  ∏ i, labelProd (ι i) (h i) (r i) (x i)

theorem private_factor [∀ i, NeZero (q i)] (ι : (i : I) → ZMod p → ZMod (q i))
    (h : Hits p q) (r : I → ZMod p) :
    ∑ x, weight ι h r x = ∏ i, labelSum (ι i) (h i) (r i) :=
  (Fintype.prod_sum (fun i (x : ZMod (q i)) => labelProd (ι i) (h i) (r i) x)).symm

theorem short_exists (h : Hits p q) (hcost : cost h < 8) :
    ∃ i, (h i).length ≤ 1 := by
  by_contra! hlong
  have lower : (∑ _ : I, (2 : ℕ)) ≤ cost h :=
    Finset.sum_le_sum fun i _ => hlong i
  exact (Nat.not_le.mpr hcost) (by simpa [I] using lower)

/-- Unnormalized sum over all constrained offsets and independent private inputs. -/
def moment [NeZero p] [∀ i, NeZero (q i)] (ι : (i : I) → ZMod p → ZMod (q i))
    (h : Hits p q) (D : ZMod p) : ℚ :=
  ∑ r : Fiber D, ∑ x, weight ι h r.val x

/-- Fewer than eight hits cannot distinguish any two values of the charge. -/
theorem invisible [NeZero p] [∀ i, NeZero (q i)]
    (ι : (i : I) → ZMod p → ZMod (q i)) (h : Hits p q) (hcost : cost h < 8)
    (D D' : ZMod p) : moment ι h D = moment ι h D' := by
  obtain ⟨i, hi⟩ := short_exists h hcost
  refine marginal i D D' (fun r => ∑ x, weight ι h r x) ?_
  intro r s hrs
  rw [private_factor, private_factor]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    exact short_label _ _ hi _ _
  · rw [hrs j hj]

/-! ## Uniformity of the linear coordinates for odd moduli -/

/-- The two active private coordinates of a pair of labels. -/
def pairForms (v : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (v.1 + v.2, v.1 - v.2)

theorem pair_injective (hm : _root_.Odd m) : Function.Injective (pairForms (m := m)) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ hv
  have hs : x + y = x' + y' := congrArg Prod.fst hv
  have ht : x - y = x' - y' := congrArg Prod.snd hv
  have hd : (x - x') + (x - x') = 0 := by
    calc
      _ = (x + y) + (x - y) - ((x' + y') + (x' - y')) := by abel
      _ = 0 := by rw [hs, ht, sub_self]
  have hx := sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hm).mp hd)
  subst x'
  exact Prod.ext rfl (add_left_cancel hs)

def pairEquiv [NeZero m] (hm : _root_.Odd m) :
    (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) :=
  Equiv.ofBijective pairForms (pair_injective hm).bijective_of_finite

abbrev Common (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Offset plus the four linear forms in the order j+, j−, l+, l−. -/
def translated (a : I → ZMod p) (u : Common p) : I → ZMod p :=
  ![a 0 + (u.1 + u.2.1), a 1 + (u.1 - u.2.1),
    a 2 + (u.1 + u.2.2), a 3 + (u.1 - u.2.2)]

theorem charge_translated (a : I → ZMod p) (u : Common p) :
    charge (translated a u) = charge a := by
  change a 0 + (u.1 + u.2.1) + (a 1 + (u.1 - u.2.1)) -
    (a 2 + (u.1 + u.2.2)) - (a 3 + (u.1 - u.2.2)) = a 0 + a 1 - a 2 - a 3
  abel

def commonMap (a : I → ZMod p) (u : Common p) : Fiber (charge a) :=
  ⟨translated a u, charge_translated a u⟩

theorem fiber_ext {D : ZMod p} {r s : Fiber D}
    (h0 : r.val 0 = s.val 0) (h1 : r.val 1 = s.val 1) (h2 : r.val 2 = s.val 2) :
    r = s := by
  have hh : charge r.val = charge s.val := r.property.trans s.property.symm
  unfold charge at hh
  rw [h0, h1, h2] at hh
  have h3 : r.val 3 = s.val 3 := sub_right_inj.mp hh
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The only constraint on the four common readings is their charge.
The first pair determines x,y, the third reading determines z. -/
theorem common_bijective [NeZero p] (hp : _root_.Odd p) (a : I → ZMod p) :
    Function.Bijective (commonMap a) := by
  constructor
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hv
    have h0 : a 0 + (x + y) = a 0 + (x' + y') :=
      congrArg (fun r : Fiber (charge a) => r.val 0) hv
    have h1 : a 1 + (x - y) = a 1 + (x' - y') :=
      congrArg (fun r : Fiber (charge a) => r.val 1) hv
    have h2 : a 2 + (x + z) = a 2 + (x' + z') :=
      congrArg (fun r : Fiber (charge a) => r.val 2) hv
    have hxy : (x, y) = (x', y') :=
      pair_injective hp (Prod.ext (add_left_cancel h0) (add_left_cancel h1))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    have hz : z = z' := add_left_cancel (add_left_cancel h2)
    rw [hz]
  · intro r
    obtain ⟨⟨x, y⟩, hxy⟩ := (pairEquiv hp).surjective (r.val 0 - a 0, r.val 1 - a 1)
    have hs : x + y = r.val 0 - a 0 := congrArg Prod.fst hxy
    have ht : x - y = r.val 1 - a 1 := congrArg Prod.snd hxy
    refine ⟨(x, y, r.val 2 - a 2 - x), fiber_ext ?_ ?_ ?_⟩
    · change a 0 + (x + y) = r.val 0
      rw [hs]
      abel
    · change a 1 + (x - y) = r.val 1
      rw [ht]
      abel
    · change a 2 + (x + (r.val 2 - a 2 - x)) = r.val 2
      abel

def commonEquiv [NeZero p] (hp : _root_.Odd p) (a : I → ZMod p) :
    Common p ≃ Fiber (charge a) :=
  Equiv.ofBijective (commonMap a) (common_bijective hp a)

/-- Reindexing the raw common sum works for any order, before the cost bound. -/
theorem translated_eq [NeZero p] [∀ i, NeZero (q i)] (hp : _root_.Odd p)
    (ι : (i : I) → ZMod p → ZMod (q i)) (h : Hits p q) (a : I → ZMod p) :
    (∑ u : Common p, ∑ x, weight ι h (translated a u) x) = moment ι h (charge a) :=
  Equiv.sum_comp (commonEquiv hp a) (fun r => ∑ x, weight ι h r.val x)

/-! ## Returning to the two original private pairs -/

variable {n : ℕ}

def moduli (m n : ℕ) : I → ℕ := ![m, m, n, n]

instance moduli_neZero [NeZero m] [NeZero n] (i : I) : NeZero (moduli m n i) := by
  fin_cases i
  · exact (inferInstance : NeZero m)
  · exact (inferInstance : NeZero m)
  · exact (inferInstance : NeZero n)
  · exact (inferInstance : NeZero n)

abbrev PairInputs (m n : ℕ) := (ZMod m × ZMod m) × (ZMod n × ZMod n)

def toPairs (m n : ℕ) : Private (moduli m n) ≃ PairInputs m n where
  toFun v := ((v 0, v 1), (v 2, v 3))
  invFun v := Fin.cons v.1.1 <| Fin.cons v.1.2 <| Fin.cons v.2.1 <| Fin.cons v.2.2 finZeroElim
  left_inv := by intro v; funext i; fin_cases i <;> rfl
  right_inv := by intro v; rfl

def privateForms (v : PairInputs m n) : Private (moduli m n) :=
  (toPairs m n).symm (pairForms v.1, pairForms v.2)

def privateEquiv [NeZero m] [NeZero n] (hm : _root_.Odd m) (hn : _root_.Odd n) :
    PairInputs m n ≃ Private (moduli m n) :=
  ((pairEquiv hm).prodCongr (pairEquiv hn)).trans (toPairs m n).symm

/-- Sum over the actual three common and four active private coordinates. -/
def linearMoment [NeZero p] [NeZero m] [NeZero n]
    (ι : (i : I) → ZMod p → ZMod (moduli m n i)) (h : Hits p (moduli m n))
    (a : I → ZMod p) : ℚ :=
  ∑ u : Common p, ∑ v : PairInputs m n, weight ι h (translated a u) (privateForms v)

theorem linearMoment_eq [NeZero p] [NeZero m] [NeZero n]
    (hp : _root_.Odd p) (hm : _root_.Odd m) (hn : _root_.Odd n)
    (ι : (i : I) → ZMod p → ZMod (moduli m n i)) (h : Hits p (moduli m n))
    (a : I → ZMod p) : linearMoment ι h a = moment ι h (charge a) := by
  rw [← translated_eq hp]
  unfold linearMoment
  apply Finset.sum_congr rfl
  intro u _
  exact Equiv.sum_comp (privateEquiv hm hn) (weight ι h (translated a u))

theorem linear_invisible [NeZero p] [NeZero m] [NeZero n]
    (hp : _root_.Odd p) (hm : _root_.Odd m) (hn : _root_.Odd n)
    (ι : (i : I) → ZMod p → ZMod (moduli m n i)) (h : Hits p (moduli m n))
    (hcost : cost h < 8) (a b : I → ZMod p) : linearMoment ι h a = linearMoment ι h b := by
  rw [linearMoment_eq hp hm hn, linearMoment_eq hp hm hn]
  exact invisible ι h hcost _ _

end

end PairLab.Odd
