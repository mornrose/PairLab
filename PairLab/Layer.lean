module
public import PairLab.ShortRelations
public import PairLab.CyclicRead
public import PairLab.Deformation

@[expose] public section
namespace PairLab.Slice
open Spectrum Splitting
open scoped Classical
noncomputable section
variable {G α U : Type} [AddCommGroup G] [Fintype G]

def Thin (A : Type) [AddCommGroup A] [Fintype A] : Prop :=
  ∀ p : ℕ, p.Prime → (Finset.univ.filter (fun x : A => p • x = 0)).card ≤ p^3

theorem four_suffices {A : Type} [AddCommGroup A] [Fintype A] (rank : Thin A) :
    FourSuffices A := by
  intro m u v test h
  simpa using Short.reduce rank u v test Finset.univ (fun _ => 1) (by simpa using h)

def EqualProducts (f g : G → ℚ) (k : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ k → ∀ u : Fin m → Dual G, (∑ j, u j) = 0 →
    (∏ j, fourier f (u j)) = ∏ j, fourier g (u j)

theorem value_sum {ι : Type} (S : Finset ι) (f : ι → Phase) :
    val (∑ j ∈ S, f j) = ∏ j ∈ S, val (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [val_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,val_add,ih]

def unit (c : ℂ) (hc : c ≠ 0) : Phase := Additive.ofMul (Units.mk0 c hc)
theorem val_unit (c : ℂ) (hc : c ≠ 0) : val (unit c hc) = c := rfl

def LayerData (p : α → U → ℝ) (f : α → G → ℚ) : Prop :=
  (∀ i, Spin (f i)) ∧
  (∀ j, Read p 1 (fun i => (f i j : ℂ))) ∧
  (∀ i k, Matches (f i) (f k))

theorem roots (u : Dual G) (x : G) : u x ^ Fintype.card G = 1 := by
  rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero, AddChar.map_zero_eq_one]

theorem ratio_witness {p : α → U → ℝ} {f : α → G → ℚ} (layer : LayerData p f)
    {x y : α} (bad : ¬ EqualProducts (f x) (f y) 8) : ∃ w : Witness p (Dual G) x y,
      ∀ i j, val (w.phase i j) = ratio (f x) (f i) (w.freq j) := by
  obtain ⟨spin,read,mat⟩ := layer
  unfold EqualProducts at bad
  push Not at bad
  obtain ⟨m,hm,u,hu,ne⟩ := bad
  have nz (j : Fin m) : fourier (f x) (u j) ≠ 0 := by
    intro he
    have hz := not_ne_iff.mp (mt ((mat x y).support (u j)).mpr (not_not.mpr he))
    exact ne ((Finset.prod_eq_zero (Finset.mem_univ j) he).trans
      (Finset.prod_eq_zero (Finset.mem_univ j) hz).symm)
  let z (i : α) (j : Fin m) := unit (ratio (f x) (f i) (u j)) ((mat x i).ratio_ne (nz j))
  have hz (j : Fin m) (i : α) : val (z i j) =
      (∑ a, (f i a : ℂ) * u j a) / ∑ a, (f x a : ℂ) * u j a := rfl
  refine ⟨⟨m,hm,u,hu,z,fun j => cyclic_base f (u j) x (fun i => z i j) (hz j),?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro he
    have h := congrArg val he
    rw [value_sum,val_zero] at h
    change (∏ j, fourier (f y) (u j) / fourier (f x) (u j)) = 1 at h
    rw [Finset.prod_div_distrib, div_eq_iff (Finset.prod_ne_zero_iff.mpr fun j _ => nz j),one_mul] at h
    exact ne h.symm
  · exact fun j => cyclic_linear p f (u j) read x (fun i => z i j) (hz j)
  · intro j k
    exact cyclic_powers p f (u j) _ Fintype.card_pos (roots (u j)) read x (fun i => z i j)
      (hz j) (fun i => (mat x i).finite_ratio (spin x) (nz j)) k

theorem short_witness {p : α → U → ℝ} {f : α → G → ℚ} (layer : LayerData p f)
    {x y : α} (bad : ¬ EqualProducts (f x) (f y) 8) : Nonempty (Witness p (Dual G) x y) := by
  obtain ⟨w,_⟩ := ratio_witness layer bad
  exact ⟨w⟩

theorem eight_of_separates {p : α → U → ℝ} {f : α → G → ℚ} (rank : Thin (Dual G))
    (layer : LayerData p f) (sep : ∀ x y, EqualProducts (f x) (f y) 8 → x = y) :
    Splits (polynomials p) 8 :=
  split_eight (four_suffices rank) (fun x y ne => short_witness layer (mt (sep x y) ne))

end
end PairLab.Slice
