module

public import PairLab.Table
public import PairLab.WindowCount
public import PairLab.Smooth

@[expose] public section

/-! The smooth, bounded, symmetric separating potential for the two patterns.
The factor 1/8 is the average over spatial signs. Each physical unordered
support is counted once, with all labelings summed inside the kernel. -/
namespace PairLab.Cluster
open Geometry Physical Witness
open scoped ContDiff Classical
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem sym8_symmetric (K : Kernel n) : Symmetric (sym8 K) := by
  intro x τ
  unfold sym8
  apply congrArg (fun z : ℝ => z / 8)
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

omit [NeZero n] in
theorem sym8_metric {K : Kernel n} (h : Metric K) : Metric (sym8 K) := by
  intro x y he
  unfold sym8
  apply congrArg (fun z : ℝ => z / 8)
  exact Finset.sum_congr rfl fun σ _ => h (x ∘ σ) (y ∘ σ) fun i j => he (σ i) (σ j)

omit [NeZero n] in
theorem sym8_range {K : Kernel n} {R : ℝ} (h : Cutoff K R) : Cutoff (sym8 K) R := by
  intro x hx i j
  by_contra bad
  apply hx
  have he (σ : Equiv.Perm (Fin n)) : K (x ∘ σ) = 0 := by
    by_contra hh
    apply bad
    simpa only [dist2, Function.comp_apply, Equiv.apply_symm_apply] using
      h _ hh (σ.symm i) (σ.symm j)
  simp only [sym8, he, Finset.sum_const_zero, zero_div]

omit [NeZero n] in
theorem sym8_bounds {K : Kernel n} (h : ∀ x, 0 ≤ K x ∧ K x ≤ 1) (x : Shape n) :
    0 ≤ sym8 K x ∧ sym8 K x ≤ (n.factorial : ℝ) / 8 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun σ _ => (h (x ∘ σ)).1) (by norm_num), ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (1 : ℝ) :=
      Finset.sum_le_sum fun σ _ => (h (x ∘ σ)).2
    _ = _ := by simp [Fintype.card_perm]

def witnessWindow : Kernel 32 := Smooth.window pts
def potential32 : Kernel 32 := sym8 witnessWindow
def radiusSq : ℝ := Smooth.diameterBound pts

theorem window_metric : Metric witnessWindow := Smooth.window_invariant pts
theorem window_cutoff : Cutoff witnessWindow radiusSq := Smooth.window_range pts

theorem potential32_smooth : ContDiff ℝ ∞ potential32 :=
  Smooth.sum_perm_smooth _ (Smooth.window_smooth pts)

theorem potential32_bounds (x : Shape 32) :
    0 ≤ potential32 x ∧ potential32 x ≤ (Nat.factorial 32 : ℝ) / 8 :=
  sym8_bounds (Smooth.window_bounds pts) x

theorem potential32_properties :
    Symmetric potential32 ∧ Metric potential32 ∧ Cutoff potential32 radiusSq :=
  ⟨sym8_symmetric _, sym8_metric window_metric, sym8_range window_cutoff⟩
theorem gap_per_cell {r : Reps} (hr : SectionOK r) :
    unordered potential32 false r radiusSq - unordered potential32 true r radiusSq = 1 / 8 := by
  rw [potential32, sym8_sum window_metric false hr, sym8_sum window_metric true hr,
    ← sub_div, ordered_gap window_metric window_cutoff (Smooth.window_lattice pts) hr]

theorem gap_per_particle {r : Reps} (hr : SectionOK r) :
    energy potential32 false r radiusSq - energy potential32 true r radiusSq =
      1 / (8 * (particles false : ℝ)) := by
  rw [energy, energy, ← same_particles, ← sub_div, gap_per_cell hr]
  rw [div_div]

theorem strict_separation {r : Reps} (hr : SectionOK r) :
    energy potential32 true r radiusSq < energy potential32 false r radiusSq := by
  apply sub_pos.mp
  rw [gap_per_particle hr]
  have h : (0 : ℝ) < (particles false : ℝ) := by exact_mod_cast positive_particles false
  exact div_pos one_pos (mul_pos (by norm_num) h)

def Admissible (K : Kernel n) (R : ℝ) : Prop :=
  Symmetric K ∧ Metric K ∧ Cutoff K R ∧ ContDiff ℝ ∞ K ∧
  ∃ B : ℝ, ∀ x, |K x| ≤ B

theorem admissible32 : Admissible potential32 radiusSq := by
  obtain ⟨hs, hm, hc⟩ := potential32_properties
  refine ⟨hs, hm, hc, potential32_smooth, (Nat.factorial 32 : ℝ) / 8, ?_⟩
  intro x
  obtain ⟨h₁,h₂⟩ := potential32_bounds x
  rwa [abs_of_nonneg h₁]

/-- The same two periodic, noncongruent patterns tie for every lower order.
There is a single fixed kernel at order 32 that distinguishes them. -/
theorem exact_threshold :
    (¬ ∃ f : Occupied false ≃ Occupied true, ∀ u v,
      sqLength crystalGram (embed (u.val - v.val)) =
        sqLength crystalGram (embed ((f u).val - (f v).val))) ∧
    (∀ (m : ℕ) [NeZero m], m < 32 → ∀ (K : Kernel m) R, Admissible K R →
      ∀ r t, SectionOK r → SectionOK t → energy K false r R = energy K true t R) ∧
    (Admissible potential32 radiusSq ∧ ∀ r, SectionOK r →
      energy potential32 true r radiusSq < energy potential32 false r radiusSq) :=
  ⟨not_congruent spatial_action,
    fun _ _ small _ _ h _ _ hr ht => unordered_tie h.2.1 h.1 (Nat.le_of_lt_succ small) hr ht _,
    admissible32, fun _ hr => strict_separation hr⟩

end
end PairLab.Cluster
