module

public import PairLab.Cell

@[expose] public section

/-!
One occupied-site test, after fixing the selector and all translation
coordinates. Packing a list groups its factors by channel and label.
The product identity holds pointwise, even for repeated sites.
-/
namespace PairLab
noncomputable section

def oddSiteValue {p l r : ℕ} (i : Odd.I) (a : ZMod p × ZMod (Odd.moduli l r i))
    (x y z : Bool) (u : CRT.Channel p l r) : ℚ :=
  Odd.occupation (Odd.codes p (Odd.moduli l r) i)
    (Odd.translated (reflectOffsets x y z (Odd.target p)) u.1 i)
    (Odd.privateForms u.2 i) a

/-- A full layer always contributes one. The other layers read just the
coordinates of their own label. -/
def siteValue (s : Site) (x y z δ : Bool) (w : CRT.Active) : ℚ :=
  let v := w.2.2.2.2
  match s with
  | .full => 1
  | .a i a => oddSiteValue i a x y z w.2.1
  | .b i a => oddSiteValue i a y x z w.2.2.1
  | .c i a => oddSiteValue i a z x y w.2.2.2.1
  | .d₁ a => Binary.oneCode 31 (xor (xor x v.1.1) a.1) (v.2.1 + a.2)
  | .d₂ a => Binary.oneCode 37 (xor (xor y v.1.2.1) a.1) (v.2.2.1 + a.2)
  | .d₃ a => Binary.oneCode 41 (xor (xor z v.1.2.2) a.1) (v.2.2.2.1 + a.2)
  | .d₄ a => Binary.twoCode 43 (xor (bit δ v.1.1 v.1.2.1 v.1.2.2) a.1) (v.2.2.2.2 + a.2)

private theorem test_binary (P : Prop) [Decidable P] :
    (if P then (1 : ℚ) else 0) = 0 ∨ (if P then (1 : ℚ) else 0) = 1 := by
  by_cases h : P <;> simp [h]

private theorem twoCode_binary (s : Bool) (t : ZMod 43) :
    Binary.twoCode 43 s t = 0 ∨ Binary.twoCode 43 s t = 1 := by
  let k : ZMod 43 := if s then 2 else 1
  have hk : k ≠ -k := by
    unfold k
    cases s <;> decide
  have sep (a b u : ZMod 43) (hne : a ≠ b) :
      let v := (if u = a then (1 : ℚ) else 0) + (if u = b then (1 : ℚ) else 0)
      v = 0 ∨ v = 1 := by
    by_cases hu : u = a
    · subst u
      simp [hne]
    · simp only [ite_eq_right hu, zero_add]
      apply test_binary
  exact sep k (-k) t hk

theorem siteValue_binary (s : Site) (x y z δ : Bool) (w : CRT.Active) :
    siteValue s x y z δ w = 0 ∨ siteValue s x y z δ w = 1 := by
  cases s with
  | full => exact Or.inr rfl
  | a _ _ | b _ _ | c _ _ =>
    simp only [siteValue, oddSiteValue, Odd.occupation]
    apply test_binary
  | d₁ _ | d₂ _ | d₃ _ =>
    simp only [siteValue, Binary.oneCode]
    apply test_binary
  | d₄ _ =>
    simp only [siteValue]
    apply twoCode_binary

def occupied (s : Site) (x y z δ : Bool) (w : CRT.Active) : Bool :=
  decide (siteValue s x y z δ w = 1)

theorem siteValue_eq_indicator (s : Site) (x y z δ : Bool) (w : CRT.Active) :
    siteValue s x y z δ w = if occupied s x y z δ w then 1 else 0 := by
  unfold occupied
  rcases siteValue_binary s x y z δ w with h | h <;> simp [h]

private theorem weight_put {p : ℕ} {q : Odd.I → ℕ}
    (ι : (i : Odd.I) → ZMod p → ZMod (q i)) (h : Odd.Hits p q)
    (i : Odd.I) (a : ZMod p × ZMod (q i)) (r : Odd.I → ZMod p) (v : Odd.Private q) :
    Odd.weight ι (put h i a) r v =
      Odd.occupation (ι i) (r i) (v i) a * Odd.weight ι h r v := by
  let t := Odd.occupation (ι i) (r i) (v i) a
  have each (j : Odd.I) :
      Odd.labelProd (ι j) (put h i a j) (r j) (v j) =
        (if j = i then t else 1) * Odd.labelProd (ι j) (h j) (r j) (v j) := by
    by_cases hj : j = i
    · subst j
      simp [put, Odd.labelProd, t]
    · simp [put, hj]
  have single : (∏ j : Odd.I, if j = i then t else 1) = t := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl]
    intro j _ hj
    exact ite_eq_right hj
  simp only [Odd.weight, each, Finset.prod_mul_distrib, single]
  rfl

theorem oddValue_put {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (h : Packet p l r) (i : Odd.I) (a : ZMod p × ZMod (Odd.moduli l r i))
    (x y z : Bool) (u : CRT.Channel p l r) :
    oddValue (put h i a) x y z u = oddSiteValue i a x y z u * oddValue h x y z u :=
  weight_put (Odd.codes p (Odd.moduli l r)) h i a
    (Odd.translated (reflectOffsets x y z (Odd.target p)) u.1) (Odd.privateForms u.2)

private theorem productAt_cons {b : ℕ} (f : Binary.Code b) (a : Binary.Hit b)
    (l : List (Binary.Hit b)) (s : Bool) (k : ZMod b) :
    productAt f (a :: l) s k = f (xor s a.1) (k + a.2) * productAt f l s k := by
  simp only [productAt, List.map_cons, List.prod_cons]

theorem readValue_prepend (s : Site) (h : Diagram) (x y z δ : Bool) (w : CRT.Active) :
    readValue (prepend s h) x y z δ w = siteValue s x y z δ w * readValue h x y z δ w := by
  cases s <;>
    simp only [prepend, siteValue, readValue, oddValue_put, binaryValue, productAt_cons, one_mul]
    <;> ac_rfl

theorem readValue_empty (x y z δ : Bool) (w : CRT.Active) :
    readValue empty x y z δ w = 1 := by
  simp [readValue, empty, oddValue, Odd.weight, Odd.labelProd, binaryValue, productAt]

theorem readValue_pack (L : List Site) (x y z δ : Bool) (w : CRT.Active) :
    readValue (pack L) x y z δ w = (L.map fun s => siteValue s x y z δ w).prod := by
  induction L with
  | nil => exact readValue_empty x y z δ w
  | cons s L ih =>
    change readValue (prepend s (pack L)) x y z δ w = _
    rw [readValue_prepend, ih, List.map_cons, List.prod_cons]

/-- Equivalently, the packed product indicates that all sites are occupied. -/
theorem readValue_pack_indicator (L : List Site) (x y z δ : Bool) (w : CRT.Active) :
    readValue (pack L) x y z δ w =
      if L.all (fun s => occupied s x y z δ w) then 1 else 0 := by
  induction L with
  | nil => simpa [pack] using readValue_empty x y z δ w
  | cons s L ih =>
    change readValue (prepend s (pack L)) x y z δ w = _
    rw [readValue_prepend, siteValue_eq_indicator, ih, List.all_cons]
    cases occupied s x y z δ w <;> simp

theorem readValue_pack_binary (L : List Site) (x y z δ : Bool) (w : CRT.Active) :
    readValue (pack L) x y z δ w = 0 ∨ readValue (pack L) x y z δ w = 1 := by
  rw [readValue_pack_indicator]
  apply test_binary

end
end PairLab
