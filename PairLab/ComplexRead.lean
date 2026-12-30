module

public import PairLab.Splitting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Complex observations are pairs of real polynomials; no complex coefficients
are added to the output selector. Interpolation runs on already readable powers,
so it never multiplies the occupancy degree by the number of values. -/
namespace PairLab.Slice
open Splitting MvPolynomial
open scoped Classical
noncomputable section
variable {α U : Type} {p : α → U → ℝ} {n m : ℕ}

def Read (p : α → U → ℝ) (n : ℕ) (z : α → ℂ) : Prop :=
  (fun a => (z a).re) ∈ (polynomials p).level n ∧
  (fun a => (z a).im) ∈ (polynomials p).level n

namespace Read
variable {z w : α → ℂ}

theorem const (c : ℂ) : Read p n (fun _ => c) := by
  have hc (x : ℝ) : (fun _ => x) ∈ (polynomials p).level n :=
    ⟨C x, by simp, by simp⟩
  exact ⟨hc _,hc _⟩

theorem mono (hz : Read p n z) (le : n ≤ m) : Read p m z :=
  ⟨(polynomials p).mono le hz.1, (polynomials p).mono le hz.2⟩

theorem add (hz : Read p n z) (hw : Read p n w) : Read p n (fun i => z i + w i) := by
  simp only [Read,Complex.add_re,Complex.add_im]
  exact ⟨Submodule.add_mem _ hz.1 hw.1,Submodule.add_mem _ hz.2 hw.2⟩

theorem sub (hz : Read p n z) (hw : Read p n w) : Read p n (fun i => z i - w i) := by
  simp only [Read,Complex.sub_re,Complex.sub_im]
  exact ⟨Submodule.sub_mem _ hz.1 hw.1,Submodule.sub_mem _ hz.2 hw.2⟩

theorem mul (hz : Read p n z) (hw : Read p m w) : Read p (n+m) (fun i => z i * w i) := by
  let P := polynomials p
  simp only [Read,Complex.mul_re,Complex.mul_im]
  exact ⟨Submodule.sub_mem _ (P.mul hz.1 hw.1) (P.mul hz.2 hw.2),
    Submodule.add_mem _ (P.mul hz.1 hw.2) (P.mul hz.2 hw.1)⟩

theorem scale (c : ℂ) (hz : Read p n z) : Read p n (fun i => z i * c) :=
  hz.mul (const (n := 0) c)

theorem sum {I : Type} (S : Finset I) (u : α → I → ℂ)
    (h : ∀ j ∈ S, Read p n (fun i => u i j)) :
    Read p n (fun i => ∑ j ∈ S, u i j) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {I : Type} (S : Finset I) (u : α → I → ℂ)
    (h : ∀ j ∈ S, Read p n (fun i => u i j)) :
    Read p (S.card * n) (fun i => ∏ j ∈ S, u i j) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul]
    rw [Nat.add_comm]
    exact (h a (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod_list {I : Type} (L : List I) (u : α → I → ℂ)
    (h : ∀ j, Read p n (fun i => u i j)) :
    Read p (L.length * n) (fun i => (L.map (u i)).prod) := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil]; exact const _
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_mul,one_mul]
    rw [Nat.add_comm]
    exact (h a).mul ih

theorem interpolate (hz : ∀ k : ℕ, Read p n (fun i => z i ^ k)) (b : ℂ)
    (S : Finset ℂ) (hb : b ∉ S) (k : ℕ) :
    Read p n (fun i => (∏ a ∈ S, ((z i - a) / (b - a))) * z i ^ k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using hz k
  | @insert a S ha ih =>
    have hh := fun k => ih (fun he => hb (Finset.mem_insert_of_mem he)) k
    have H := ((hh (k+1)).sub ((hh k).scale a)).scale (b-a)⁻¹
    convert H using 1
    funext i
    rw [Finset.prod_insert ha, pow_succ]
    ring

theorem indicator (hz : ∀ k : ℕ, Read p n (fun i => z i ^ k)) (b : ℂ)
    (A : Finset α) :
    ∃ v ∈ (polynomials p).level n, ∀ i ∈ A, v i = if z i = b then 1 else 0 := by
  let S := (A.image z).erase b
  refine ⟨_, (interpolate hz b S (Finset.notMem_erase _ _) 0).1, ?_⟩
  intro i hi
  simp only [pow_zero,mul_one]
  split
  · next he =>
    rw [he, Finset.prod_eq_one]
    · rfl
    intro a ha
    exact div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm)
  · next he =>
    have hm : z i ∈ S := Finset.mem_erase.mpr ⟨he,Finset.mem_image_of_mem _ hi⟩
    rw [Finset.prod_eq_zero hm (by simp)]
    rfl
end Read

def Divides (p : α → U → ℝ) (n : ℕ) (A : Finset α) : Prop :=
  ∃ (u : α → ℝ) (x y : α), x ∈ A ∧ y ∈ A ∧ u x ≠ u y ∧
    ∀ b ∈ A.image u, ∃ f ∈ (polynomials p).level n, ∀ i ∈ A, f i = if u i = b then 1 else 0

theorem divides_indicator {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (P : α → Prop) [DecidablePred P] (px : P x) (py : ¬ P y)
    {f : α → ℝ} (hf : f ∈ (polynomials p).level n)
    (h : ∀ i ∈ A, f i = if P i then 1 else 0) : Divides p n A := by
  let u := fun i => if P i then (1:ℝ) else 0
  refine ⟨u,x,y,hx,hy,by simp [u,px,py],?_⟩
  intro b hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  by_cases hj : P j
  · refine ⟨f,hf,?_⟩
    intro i hi
    by_cases hi' : P i <;> simp [h i hi,u,hj,hi']
  · refine ⟨_,Submodule.sub_mem _ ((polynomials p).one n) hf,?_⟩
    intro i hi
    by_cases hi' : P i <;> simp [Pi.sub_apply,h i hi,u,hj,hi']

theorem divides_powers {z : α → ℂ} {A : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (ne : z x ≠ z y)
    (hz : ∀ k : ℕ, Read p n (fun i => z i ^ k)) : Divides p n A := by
  obtain ⟨f,hf,h⟩ := Read.indicator hz (z x) A
  exact divides_indicator hx hy (fun i => z i = z x) rfl (Ne.symm ne) hf h

theorem divides_sign {z : α → ℂ} {A : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (one : z x = 1) (ne : z y ≠ 1)
    (hz : Read p n z) (sq : ∀ i ∈ A, z i ^ 2 = 1) : Divides p n A := by
  have read := Submodule.smul_mem _ (2⁻¹ : ℝ)
    (Submodule.add_mem _ ((polynomials p).one n) hz.1)
  apply divides_indicator hx hy (fun i => z i = 1) one ne read
  intro i hi
  change (2⁻¹ : ℝ) * (1 + (z i).re) = _
  rcases sq_eq_one_iff.mp (sq i hi) with e | e <;> simp [e] <;> norm_num

end
end PairLab.Slice
