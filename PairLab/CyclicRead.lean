module

public import PairLab.CyclicPhase
public import PairLab.Eight

@[expose] public section

/-!
The doubled-phase power test for a layer of rational signals. The two
generator indices chosen for a power are fixed across the layer. All
denominators are computed on the reference signal.
-/
namespace PairLab.Slice
noncomputable section

variable {α U ι : Type} [Fintype ι]

theorem val_integer_smul (k : ℤ) (z : Phase) : val (k • z) = val z ^ k :=
  Units.val_zpow_eq_zpow_val z.toMul k

theorem val_doubled_smul (k : ℤ) (z : Phase) :
    val (k • (2 • z)) = val z ^ (2 * k) := by
  rw [val_integer_smul, val_smul, zpow_mul]
  norm_num

theorem read_ratio (p : α → U → ℝ) (f : α → ι → ℚ) (w : ι → ℂ)
    (read : ∀ j, Read p 1 (fun i => (f i j : ℂ))) (x : α) (a : ℕ) :
    Read p 1 (fun i => (∑ j, (f i j : ℂ) * w j ^ a) / ∑ j, (f x j : ℂ) * w j ^ a) := by
  simp only [div_eq_mul_inv]
  apply Read.scale
  exact Read.sum Finset.univ (fun i j => (f i j : ℂ) * w j ^ a)
    (fun j _ => (read j).scale (w j ^ a))

theorem cyclic_linear (p : α → U → ℝ) (f : α → ι → ℚ) (w : ι → ℂ)
    (read : ∀ j, Read p 1 (fun i => (f i j : ℂ))) (x : α) (z : α → Phase)
    (hz : ∀ i, val (z i) = (∑ j, (f i j : ℂ) * w j) / ∑ j, (f x j : ℂ) * w j) :
    Read p 1 (fun i => val (z i)) := by
  simpa only [hz, pow_one] using read_ratio p f w read x 1

theorem cyclic_base (f : α → ι → ℚ) (w : ι → ℂ) (x : α) (z : α → Phase)
    (hz : ∀ i, val (z i) = (∑ j, (f i j : ℂ) * w j) / ∑ j, (f x j : ℂ) * w j) :
    z x = 0 := by
  have hn : (∑ j, (f x j : ℂ) * w j) ≠ 0 := by
    intro h
    exact (z x).toMul.ne_zero ((hz x).trans (by rw [h, div_zero]))
  exact (val_eq_one _).mp ((hz x).trans (div_self hn))

theorem cyclic_powers (p : α → U → ℝ) (f : α → ι → ℚ) (w : ι → ℂ)
    (d : ℕ) (hd : 0 < d) (hw : ∀ j, w j ^ d = 1)
    (read : ∀ j, Read p 1 (fun i => (f i j : ℂ))) (x : α) (z : α → Phase)
    (hz : ∀ i, val (z i) = (∑ j, (f i j : ℂ) * w j) / ∑ j, (f x j : ℂ) * w j)
    (hfin : ∀ i, IsOfFinOrder (val (z i))) (k : ℤ) :
    Read p 2 (fun i => val (k • (2 • z i))) := by
  let : NeZero d := ⟨hd.ne'⟩
  let F (i : α) (a : ℕ) := (∑ j, (f i j : ℂ) * w j ^ a) / ∑ j, (f x j : ℂ) * w j ^ a
  have signed (i : α) : CyclicPhase.Signed d (F i) :=
    CyclicPhase.signed_complex d w hw (f i) (f x) (by rw [← hz i]; exact hfin i)
  obtain ⟨a, b, _, _, h⟩ := CyclicPhase.shared_product F signed k
  have eq : (fun i => val (k • (2 • z i))) = fun i => F i a * F i b := by
    funext i
    rw [h i, val_doubled_smul, hz i]
    simp only [F, pow_one]
  rw [eq]
  exact (read_ratio p f w read x a).mul (read_ratio p f w read x b)

end
end PairLab.Slice
