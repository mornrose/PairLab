module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Lifting a Noetherian symbol ring to a complete filtered ring.
Multiplication in R need not commute. The degree projections are needed
only on multiples of single homogeneous symbols. Completeness will be
applied to coefficients in R, never to a left ideal.
-/
namespace PairLab.CompleteGraded
open scoped Classical
noncomputable section

/-- The symbol in degree n is defined on F n. It can be zero, exactly
when the same element belongs to F (n+1). -/
structure Data (R P : Type) [Ring R] [CommRing P] where
  F : ℕ → AddSubgroup R
  full : ∀ x, x ∈ F 0
  step : ∀ n, F (n+1) ≤ F n
  sep : ∀ x, (∀ n, x ∈ F n) → x = 0
  complete : ∀ u : ℕ → R, (∀ n, u (n+1) - u n ∈ F n) →
    ∃ x, ∀ n, x - u n ∈ F n
  mul : ∀ i j {x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i+j)
  lead : ∀ n, F n →+ P
  ker : ∀ n (x : F n), lead n x = 0 ↔ x.val ∈ F (n+1)
  lead_mul : ∀ i j (x : F i) (y : F j),
    lead (i+j) ⟨x.val * y.val, mul i j x.property y.property⟩ = lead i x * lead j y
  proj : ℕ → P →+ P
  fixed : ∀ n (x : F n), proj n (lead n x) = lead n x
  lift : ∀ n c, ∃ x : F n, lead n x = proj n c
  component : ∀ n d c (x : F d), proj n (c * lead d x) =
    if d ≤ n then proj (n-d) c * lead d x else 0

namespace Data
variable {R P : Type} [Ring R] [CommRing P] (D : Data R P)

theorem mono : Antitone D.F := antitone_nat_of_succ_le D.step

theorem right_mul {n : ℕ} {x : R} (hx : x ∈ D.F n) (y : R) : x * y ∈ D.F n :=
  D.mul n 0 hx (D.full y)

theorem left_mul {n : ℕ} {y : R} (x : R) (hy : y ∈ D.F n) : x * y ∈ D.F n := by
  simpa only [zero_add] using D.mul 0 n (D.full x) hy

theorem first_nonzero {x : R} (hx : x ≠ 0) :
    ∃ n, ∃ h : x ∈ D.F n, D.lead n ⟨x, h⟩ ≠ 0 := by
  by_contra h
  apply hx
  apply D.sep
  intro n
  induction n with
  | zero => exact D.full x
  | succ n ih =>
    exact (D.ker n ⟨x, ih⟩).mp (by_contra fun hn => h ⟨n, ih, hn⟩)

include D in
theorem noZeroDivisors [NoZeroDivisors P] : NoZeroDivisors R := by
  constructor
  intro x y h
  by_contra! hne
  obtain ⟨i, hi, hxi⟩ := D.first_nonzero hne.1
  obtain ⟨j, hj, hyj⟩ := D.first_nonzero hne.2
  have hz : (⟨x * y, D.mul i j hi hj⟩ : D.F (i+j)) = 0 := Subtype.ext h
  exact mul_ne_zero hxi hyj ((D.lead_mul i j ⟨x, hi⟩ ⟨y, hj⟩).symm.trans
    ((congrArg (D.lead (i+j)) hz).trans (map_zero _)))

include D in
theorem domain [Nontrivial R] [IsDomain P] : IsDomain R := by
  let : NoZeroDivisors R := D.noZeroDivisors
  let : IsCancelMulZero R := NoZeroDivisors.toIsCancelMulZero
  exact ⟨⟩

/-! ## Homogeneous reduction -/

/-- Lift just the degree n contribution of a left multiple. For d > n
it contributes zero and no negative filtration degree is used. -/
theorem extract (n d : ℕ) (c : P) (x : D.F d) :
    ∃ (r : R) (y : D.F n), r ∈ D.F (n-d) ∧ y.val = r * x.val ∧
      D.lead n y = D.proj n (c * D.lead d x) := by
  rw [D.component]
  by_cases h : d ≤ n
  · rw [ite_eq_left h]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel]
    obtain ⟨z, hz⟩ := D.lift j c
    exact ⟨z.val, ⟨_, D.mul j d z.property x.property⟩, z.property, rfl,
      (D.lead_mul j d z x).trans (congrArg (· * D.lead d x) hz)⟩
  · rw [ite_eq_right h]
    exact ⟨0, 0, (D.F _).zero_mem, (zero_mul _).symm, map_zero _⟩

/-- The set of symbols of a left ideal includes the symbols at every
available level. Its P-span is the initial ideal used below. -/
def symbols (J : Submodule R R) : Set P :=
  {p | ∃ n, ∃ x : D.F n, x.val ∈ J ∧ D.lead n x = p}

section Family
variable {I : Type} [Fintype I] (d : I → ℕ) (g : ∀ i, D.F (d i))

theorem reduce (n : ℕ) (z : D.F n) (c : I → P)
    (hc : (∑ i, c i * D.lead (d i) (g i)) = D.lead n z) :
    ∃ r : I → R, (∀ i, r i ∈ D.F (n - d i)) ∧
      z.val - (∑ i, r i * (g i).val) ∈ D.F (n+1) := by
  choose r y hr hy hl using fun i => D.extract n (d i) (c i) (g i)
  have he : D.lead n (∑ i, y i) = D.lead n z := by
    rw [map_sum]
    simp only [hl, ← map_sum, hc, D.fixed]
  have hs : (∑ i, y i).val = ∑ i, r i * (g i).val := by
    change (D.F n).subtype (∑ i, y i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hy i
  refine ⟨r, hr, ?_⟩
  rw [← hs]
  exact (D.ker n (z - ∑ i, y i)).mp (by rw [map_sub, he, sub_self])

/-- The coefficients act on the left, so no interchange of factors
is used when passing back to the original ring. -/
def combination : (I → R) →+ R where
  toFun c := ∑ i, c i * (g i).val
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Iterated homogeneous reduction produces an exact equality in R.
All the coefficient sequences converge after the same finite shift,
which may be taken to be the sum of the generator degrees. -/
theorem exact_of_steps (x : R)
    (red : ∀ n (a : I → R), x - D.combination d g a ∈ D.F n →
      ∃ r : I → R, (∀ i, r i ∈ D.F (n - d i)) ∧
        x - D.combination d g a - D.combination d g r ∈ D.F (n+1)) :
    ∃ c : I → R, D.combination d g c = x := by
  let A (n : ℕ) := {a : I → R // x - D.combination d g a ∈ D.F n}
  have extend (n : ℕ) (a : A n) :
      ∃ b : A (n+1), ∀ i, b.val i - a.val i ∈ D.F (n - d i) := by
    obtain ⟨r, hr, hn⟩ := red n a.val a.property
    refine ⟨⟨a.val + r, by rw [map_add, ← sub_sub]; exact hn⟩, fun i => ?_⟩
    change a.val i + r i - a.val i ∈ _
    rw [add_sub_cancel_left]
    exact hr i
  choose next hnext using extend
  let s : ∀ n, A n := Nat.rec (motive := A) ⟨0, D.full _⟩ next
  have inc (n : ℕ) (i : I) :
      (s (n+1)).val i - (s n).val i ∈ D.F (n - d i) := hnext n (s n) i
  let B := ∑ i, d i
  have limits (i : I) : ∃ c : R, ∀ n, c - (s (B+n)).val i ∈ D.F n := by
    have di : d i ≤ B := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    refine D.complete (fun n => (s (B+n)).val i) ?_
    intro n
    exact D.mono (show n ≤ B+n - d i by omega) (inc (B+n) i)
  choose c hc using limits
  refine ⟨c, (sub_eq_zero.mp (D.sep (x - D.combination d g c) ?_)).symm⟩
  intro n
  have hr := D.mono (Nat.le_add_left n B) (s (B+n)).property
  have hdiff : D.combination d g (c - (s (B+n)).val) ∈ D.F n :=
    (D.F n).sum_mem fun i _ => D.right_mul (hc i n) (g i).val
  rw [map_sub] at hdiff
  have h := (D.F n).sub_mem hr hdiff
  rwa [sub_sub_sub_cancel_right] at h

end Family

/-! ## Generators of a left ideal and closedness -/

def Approximable (J : Submodule R R) (x : R) : Prop :=
  ∀ n, ∃ y ∈ J, x - y ∈ D.F n

theorem approx_sub {J : Submodule R R} {x y : R}
    (hx : D.Approximable J x) (hy : y ∈ J) : D.Approximable J (x - y) := by
  intro n
  obtain ⟨z, hz, he⟩ := hx n
  exact ⟨z - y, J.sub_mem hz hy, by rw [sub_sub_sub_cancel_right]; exact he⟩

/-- To compute the symbol at degree n, approximating only through
degree n+1 suffices. This lemma does not assume closedness. -/
theorem symbol_of_approx {J : Submodule R R} (n : ℕ) (x : D.F n)
    (hx : D.Approximable J x.val) : D.lead n x ∈ D.symbols J := by
  obtain ⟨y, hy, he⟩ := hx (n+1)
  have hF : y ∈ D.F n := by
    have h := (D.F n).sub_mem x.property (D.step n he)
    rwa [sub_sub_cancel] at h
  let z : D.F n := ⟨y, hF⟩
  have eq : D.lead n (x - z) = 0 := (D.ker n _).mpr he
  rw [map_sub] at eq
  exact ⟨n, z, hy, (sub_eq_zero.mp eq).symm⟩

variable [IsNoetherianRing P]

/-- A single finite set of actual elements of J generates even the
elements approximable by J to every order. -/
theorem finite_generators (J : Submodule R R) :
    ∃ S : Finset R, (↑S : Set R) ⊆ J ∧
      ∀ x, D.Approximable J x → x ∈ Submodule.span R (↑S : Set R) := by
  obtain ⟨T, hT, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := P) (D.symbols J)).mp
      (IsNoetherian.noetherian _)
  choose d g hg hl using fun i : T => (show i.val ∈ D.symbols J from hT i.property)
  let S := Finset.univ.image fun i : T => (g i).val
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hg i
  intro x hx
  have red (n : ℕ) (a : T → R) (h : x - D.combination d g a ∈ D.F n) :
      ∃ r : T → R, (∀ i, r i ∈ D.F (n - d i)) ∧
        x - D.combination d g a - D.combination d g r ∈ D.F (n+1) := by
    have mem : D.combination d g a ∈ J := J.sum_mem fun i _ => J.smul_mem (a i) (hg i)
    let z : D.F n := ⟨_, h⟩
    have hs : D.lead n z ∈ Submodule.span P (↑T : Set P) := by
      rw [← he]
      exact Submodule.subset_span (D.symbol_of_approx n z (D.approx_sub hx mem))
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hs
    exact D.reduce d g n z c (by simpa only [hl, smul_eq_mul] using hc)
  obtain ⟨c, hc⟩ := D.exact_of_steps d g x red
  rw [← hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
    (Submodule.subset_span (show (g i).val ∈ S from
      Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem closed (J : Submodule R R) {x : R} (hx : D.Approximable J x) : x ∈ J := by
  obtain ⟨S, hS, gen⟩ := D.finite_generators J
  exact Submodule.span_le.mpr hS (gen x hx)

include D in
theorem noetherian : IsNoetherian R R := by
  apply isNoetherian_def.mpr
  intro J
  obtain ⟨S, hS, gen⟩ := D.finite_generators J
  refine ⟨S, le_antisymm (Submodule.span_le.mpr hS) ?_⟩
  intro x hx
  exact gen x (fun n => ⟨x, hx, by rw [sub_self]; exact (D.F n).zero_mem⟩)

end Data
end
end PairLab.CompleteGraded
