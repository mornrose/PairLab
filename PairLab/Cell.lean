module

public import PairLab.CRT
public import PairLab.Signs

@[expose] public section

/-! A sample is one cell translation and one of the eight axis signs. -/
namespace PairLab
noncomputable section

def oddValue {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (h : Packet p l r) (x y z : Bool) (u : CRT.Channel p l r) : ℚ :=
  Odd.weight (Odd.codes p (Odd.moduli l r)) h
    (Odd.translated (reflectOffsets x y z (Odd.target p)) u.1) (Odd.privateForms u.2)

theorem oddValue_sum {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (h : Packet p l r) (x y z : Bool) :
    ∑ u, oddValue h x y z u = oddRaw h x y z := by
  rw [Fintype.sum_prod_type]
  rfl

def productAt {b : ℕ} (f : Binary.Code b) (l : List (Binary.Hit b)) (s : Bool)
    (k : ZMod b) : ℚ := (l.map fun a => f (xor s a.1) (k+a.2)).prod

def binaryValue (h : Last) (x y z δ : Bool) (w : CRT.Fourth) : ℚ :=
  productAt (Binary.oneCode 31) h.first (xor x w.1.1) w.2.1 *
  productAt (Binary.oneCode 37) h.second (xor y w.1.2.1) w.2.2.1 *
  productAt (Binary.oneCode 41) h.third (xor z w.1.2.2) w.2.2.2.1 *
  productAt (Binary.twoCode 43) h.fourth (bit δ w.1.1 w.1.2.1 w.1.2.2) w.2.2.2.2

private theorem private_sum {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℚ) (b : B → ℚ) (c : C → ℚ) (d : D → ℚ) :
    (∑ w : A × B × C × D, a w.1 * b w.2.1 * c w.2.2.1 * d w.2.2.2) =
      (∑ i, a i) * (∑ j, b j) * (∑ k, c k) * (∑ l, d l) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem binaryValue_sum (h : Last) (x y z δ : Bool) :
    ∑ w, binaryValue h x y z δ w = binaryRaw h x y z δ := by
  unfold binaryRaw Binary.translate
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact private_sum
    (productAt (Binary.oneCode 31) h.first (xor x i))
    (productAt (Binary.oneCode 37) h.second (xor y j))
    (productAt (Binary.oneCode 41) h.third (xor z k))
    (productAt (Binary.twoCode 43) h.fourth (bit δ i j k))

def readValue (h : Diagram) (x y z δ : Bool) (w : CRT.Active) : ℚ :=
  oddValue h.a x y z w.2.1 * oddValue h.b y x z w.2.2.1 *
  oddValue h.c z x y w.2.2.2.1 * binaryValue h.d x y z δ w.2.2.2.2

def atSign (query : CRT.Selector → Diagram) (δ x y z : Bool) : ℚ :=
  ∑ t : CRT.Cell, readValue (query (CRT.coordinates t).1) x y z δ (CRT.coordinates t)

theorem atSign_eq (query : CRT.Selector → Diagram) (δ x y z : Bool) :
    atSign query δ x y z =
    ∑ s, oddRaw (query s).a x y z * oddRaw (query s).b y x z *
      oddRaw (query s).c z x y * binaryRaw (query s).d x y z δ := by
  refine (CRT.sum_by_selector (fun s => oddValue (query s).a x y z)
    (fun s => oddValue (query s).b y x z) (fun s => oddValue (query s).c z x y)
    (fun s => binaryValue (query s).d x y z δ)).trans ?_
  simp only [oddValue_sum, binaryValue_sum]

abbrev Sample := Bool × Bool × Bool × CRT.Cell

def full (query : CRT.Selector → Diagram) (δ : Bool) : ℚ :=
  ∑ t : Sample, readValue (query (CRT.coordinates t.2.2.2).1)
    t.1 t.2.1 t.2.2.1 δ (CRT.coordinates t.2.2.2)

private theorem sample_sum {T : Type} [Fintype T] (f : Bool × Bool × Bool × T → ℚ) :
    (∑ w, f w) = ∑ x, ∑ y, ∑ z, ∑ t, f (x,y,z,t) := by
  simp only [Fintype.sum_prod_type]

private theorem switch {T : Type} [Fintype T] (f : Bool → Bool → Bool → T → ℚ) :
    (∑ x, ∑ y, ∑ z, ∑ t, f x y z t) = ∑ t, ∑ x, ∑ y, ∑ z, f x y z t := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset Bool))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset Bool))]
  apply Finset.sum_congr rfl
  intro y _
  exact Finset.sum_comm

theorem full_eq (query : CRT.Selector → Diagram) (δ : Bool) :
    full query δ = ∑ s, (query s).sum δ := by
  rw [full, sample_sum]
  change (∑ x, ∑ y, ∑ z, atSign query δ x y z) = _
  simp only [atSign_eq]
  rw [switch]
  exact Finset.sum_congr rfl fun s _ => raw_reduction (query s) δ

theorem full_invisible (query : CRT.Selector → Diagram) (hc : ∀ s, (query s).cost ≤ 31) :
    full query false = full query true := by
  rw [full_eq, full_eq]
  exact Finset.sum_congr rfl fun s _ => (query s).invisible (hc s)

end
end PairLab
