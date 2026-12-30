module

public import PairLab.Smooth

@[expose] public section

/-!
Window readings when the geometric penalty is small.
P indexes the physical particles in the finite neighbourhood, including
the outer shell. Z indexes all predicted sites, including auxiliary queries.
K indexes the residuals in the frame's squared distance table.
-/
namespace PairLab.FlatWindows
open scoped ContDiff Classical
noncomputable section

/-- Applied to squared distance, with inner and outer radii a and b. -/
def cutoff (a b t : ℝ) : ℝ := Real.smoothTransition ((b^2 - t) / (b^2 - a^2))

theorem cutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem cutoff_bounds (a b t : ℝ) : 0 ≤ cutoff a b t ∧ cutoff a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem plateau {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hd : 0 ≤ d) (h : d ≤ a) :
    cutoff a b (d^2) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h₂ : a^2 < b^2 := by nlinarith
  rw [le_div_iff₀ (sub_pos.mpr h₂)]
  linarith [pow_le_pow_left₀ hd h 2]

theorem vanishes {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : b ≤ d) :
    cutoff a b (d^2) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h₂ : a^2 < b^2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (ha.trans hab.le) h 2)) (sub_nonneg.mpr h₂.le)

def threshold (ε : ℝ) : ℝ := min (1/2) (ε^4 / 2)

theorem threshold_pos {ε : ℝ} (h : 0 < ε) : 0 < threshold ε := by
  unfold threshold
  positivity

structure Scene (E P Z K : Type*) where
  point : P → E
  prediction : Z → E
  root : E
  ε : ℝ
  R : ℝ
  outer : ℝ
  residual : K → ℝ

namespace Scene
variable {E P Z K : Type*} [MetricSpace E]
variable (S : Scene E P Z K)

/-- Geometric inputs, independent of the energy and of the readout values.
The factor four suffices since the nonzero support is open. -/
structure Spaced : Prop where
  positive : 0 < S.ε
  radius : 0 ≤ S.R
  collar : S.R < S.outer
  inset : ∀ z, dist (S.prediction z) S.root + 2*S.ε ≤ S.R
  labels : ∀ z w, z ≠ w → 4*S.ε ≤ dist (S.prediction z) (S.prediction w)
  particles : ∀ p q, p ≠ q → 4*S.ε ≤ dist (S.point p) (S.point q)

def weight (p : P) (z : Z) := cutoff S.ε (2*S.ε) (dist (S.point p) (S.prediction z) ^ 2)
def shell (p : P) := cutoff S.R S.outer (dist (S.point p) S.root ^ 2)
def inside (p : P) := dist (S.point p) S.root ≤ S.R

theorem bounds (p : P) (z : Z) : 0 ≤ S.weight p z ∧ S.weight p z ≤ 1 :=
  cutoff_bounds ..

variable {S} (H : S.Spaced)
include H

theorem flat {p : P} {z : Z} (h : dist (S.point p) (S.prediction z) ≤ S.ε) :
    S.weight p z = 1 :=
  plateau H.positive.le (by linarith [H.positive]) dist_nonneg h

theorem support {p : P} {z : Z} (h : S.weight p z ≠ 0) :
    dist (S.point p) (S.prediction z) < 2*S.ε :=
  lt_of_not_ge fun hfar => h (vanishes H.positive.le (by linarith [H.positive]) hfar)

theorem support_inside {p : P} {z : Z} (h : S.weight p z ≠ 0) : S.inside p :=
  (dist_triangle _ (S.prediction z) _).trans
    (by linarith [support H h, H.inset z])

theorem label_unique {p : P} {z w : Z} (hz : S.weight p z ≠ 0) (hw : S.weight p w ≠ 0) :
    z = w := by
  by_contra h
  linarith [H.labels z w h, support H hz, support H hw,
    dist_triangle_left (S.prediction z) (S.prediction w) (S.point p)]

theorem particle_unique {p q : P} {z : Z} (hp : S.weight p z ≠ 0) (hq : S.weight q z ≠ 0) :
    p = q := by
  by_contra h
  linarith [H.particles p q h, support H hp, support H hq,
    dist_triangle_right (S.point p) (S.point q) (S.prediction z)]

theorem shell_one {p : P} (h : S.inside p) : S.shell p = 1 :=
  plateau H.radius H.collar dist_nonneg h

omit H
variable [Fintype P] [Fintype Z] [Fintype K]
variable (S)

def occupancy (z : Z) : ℝ := ∑ p, S.weight p z
def mass (p : P) : ℝ := ∑ z, S.weight p z
def miss (p : P) : ℝ := S.shell p * (1 - S.mass p)
def defect (p : P) (z : Z) : ℝ := S.weight p z * dist (S.point p) (S.prediction z) ^ 4
def frameError : ℝ := (∑ k, S.residual k ^ 2) ^ 2
def penalty : ℝ := S.frameError + (∑ p, S.miss p) + ∑ p, ∑ z, S.defect p z

variable {S}
include H

section
omit [Fintype K] [Fintype P]

theorem mass_eq {p : P} {z : Z} (hz : S.weight p z ≠ 0) : S.mass p = S.weight p z := by
  exact Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
    fun _ _ h => by_contra fun hn => h (label_unique H hn hz)

theorem mass_le (p : P) : S.mass p ≤ 1 := by
  by_cases h : ∃ z, S.weight p z ≠ 0
  · obtain ⟨z, hz⟩ := h
    rw [mass_eq H hz]
    exact (S.bounds p z).2
  · push Not at h
    simp [mass, h]

theorem miss_nonneg (p : P) : 0 ≤ S.miss p :=
  mul_nonneg (cutoff_bounds ..).1 (sub_nonneg.mpr (mass_le H p))

end

omit [Fintype K] [Fintype Z] in
theorem occupancy_eq {p : P} {z : Z} (hp : S.weight p z ≠ 0) :
    S.occupancy z = S.weight p z := by
  exact Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
    fun _ _ h => by_contra fun hn => h (particle_unique H hn hp)

omit H [Fintype K] [Fintype P] [Fintype Z] in
theorem defect_nonneg (S : Scene E P Z K) (p : P) (z : Z) : 0 ≤ S.defect p z :=
  mul_nonneg (S.bounds p z).1 (by positivity)

theorem parts_le :
    S.frameError ≤ S.penalty ∧ (∀ p, S.miss p ≤ S.penalty) ∧
      (∀ p z, S.defect p z ≤ S.penalty) := by
  have a : 0 ≤ S.frameError := sq_nonneg _
  have b := Finset.sum_nonneg (s := Finset.univ) fun p _ => miss_nonneg H p
  have c (p : P) := Finset.sum_nonneg (s := Finset.univ) fun z _ => S.defect_nonneg p z
  have d := Finset.sum_nonneg (s := Finset.univ) fun p _ => c p
  unfold penalty
  refine ⟨by linarith, ?_, ?_⟩
  · intro p
    refine (Finset.single_le_sum (f := S.miss) (fun q _ => miss_nonneg H q)
      (Finset.mem_univ p)).trans ?_
    linarith
  · intro p z
    refine (Finset.single_le_sum (f := S.defect p) (fun w _ => S.defect_nonneg p w)
      (Finset.mem_univ z)).trans ?_
    refine (Finset.single_le_sum (f := fun q => ∑ w, S.defect q w)
      (fun q _ => c q) (Finset.mem_univ p)).trans ?_
    linarith

theorem nonneg : 0 ≤ S.penalty := (sq_nonneg _).trans (parts_le H).1

section
variable (small : S.penalty < threshold S.ε)
include small

theorem mass_large {p : P} (h : S.inside p) : 1/2 < S.mass p := by
  have hm := ((parts_le H).2.1 p).trans_lt (small.trans_le (min_le_left _ _))
  rw [miss, shell_one H h, one_mul] at hm
  linarith

/-- The missing-mass test forces weight above one half. The fourth-power
test then forces the site strictly inside the plateau. -/
theorem hit_flat {p : P} {z : Z} (h : S.weight p z ≠ 0) :
    dist (S.point p) (S.prediction z) < S.ε ∧ S.weight p z = 1 := by
  have hm := mass_large H small (support_inside H h)
  rw [mass_eq H h] at hm
  have hd := ((parts_le H).2.2 p z).trans_lt (small.trans_le (min_le_right _ _))
  have close : dist (S.point p) (S.prediction z) < S.ε := by
    by_contra! hfar
    apply hd.not_ge
    calc
      S.ε^4 / 2 = (1/2 : ℝ) * S.ε^4 := by ring
      _ ≤ S.defect p z := mul_le_mul hm.le (pow_le_pow_left₀ H.positive.le hfar 4)
        (by positivity) (S.bounds p z).1
  exact ⟨close, flat H close.le⟩

theorem unique_plateau {p : P} (h : S.inside p) :
    ∃! z, dist (S.point p) (S.prediction z) < S.ε ∧ S.weight p z = 1 := by
  have exists_hit : ∃ z, S.weight p z ≠ 0 := by
    by_contra! hn
    have hm := mass_large H small h
    simp [mass, hn] at hm
    linarith
  obtain ⟨z, hz⟩ := exists_hit
  exact ⟨z, hit_flat H small hz, fun _ hw => label_unique H (hw.2 ▸ one_ne_zero) hz⟩

theorem boolean (z : Z) : S.occupancy z = 0 ∨ S.occupancy z = 1 := by
  by_cases h : ∃ p, S.weight p z ≠ 0
  · obtain ⟨p, hp⟩ := h
    exact Or.inr ((occupancy_eq H hp).trans (hit_flat H small hp).2)
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun p _ => h p)

theorem occupied_iff (z : Z) :
    S.occupancy z = 1 ↔ ∃! p, dist (S.point p) (S.prediction z) < S.ε := by
  constructor
  · intro h
    have hn : (∑ p, S.weight p z) ≠ 0 := ne_of_eq_of_ne h one_ne_zero
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨p, (hit_flat H small hp).1,
      fun _ hq => particle_unique H (ne_of_eq_of_ne (flat H hq.le) one_ne_zero) hp⟩
  · rintro ⟨p, hp, _⟩
    have hf := flat H hp.le
    exact (occupancy_eq H (ne_of_eq_of_ne hf one_ne_zero)).trans hf

end

theorem residual_zero (hz : S.penalty = 0) (k : K) : S.residual k = 0 := by
  have he : S.frameError = 0 :=
    le_antisymm ((parts_le H).1.trans_eq hz) (sq_nonneg _)
  have hsum := sq_eq_zero_iff.mp he
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (S.residual i))).mp hsum k (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp hk

theorem hit_exact (hz : S.penalty = 0) {p : P} {z : Z} (h : S.weight p z ≠ 0) :
    S.point p = S.prediction z := by
  have hd : S.defect p z = 0 :=
    le_antisymm (((parts_le H).2.2 p z).trans_eq hz) (S.defect_nonneg p z)
  exact dist_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hd).resolve_left h))

theorem exact_label (hz : S.penalty = 0) {p : P} (hp : S.inside p) :
    ∃! z, S.point p = S.prediction z := by
  obtain ⟨z, h, unique⟩ := unique_plateau H (hz.trans_lt (threshold_pos H.positive)) hp
  refine ⟨z, hit_exact H hz (ne_of_eq_of_ne h.2 one_ne_zero), ?_⟩
  intro w hw
  have hd := (dist_eq_zero.mpr hw).trans_lt H.positive
  exact unique w ⟨hd, flat H hd.le⟩

/-- At zero penalty the actual and occupied predicted sets agree at every
position of the checked patch. This includes vacant positions. -/
theorem exact_patch (hz : S.penalty = 0) (x : E) (hx : dist x S.root ≤ S.R) :
    (∃ p, S.point p = x) ↔ ∃ z, S.prediction z = x ∧ S.occupancy z = 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨z, he, _⟩ := exact_label H hz (p := p) hx
    have h := flat H ((dist_eq_zero.mpr he).trans_le H.positive.le)
    exact ⟨z, he.symm, (occupancy_eq H (ne_of_eq_of_ne h one_ne_zero)).trans h⟩
  · rintro ⟨z, rfl, ho⟩
    have hn : (∑ p, S.weight p z) ≠ 0 := ne_of_eq_of_ne ho one_ne_zero
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨p, hit_exact H hz hp⟩

/-- For the reverse implication the outer taper must also be accounted
for. Any particle there with nonzero shell weight would pay a penalty. -/
theorem penalty_zero_iff : S.penalty = 0 ↔
    (∀ k, S.residual k = 0) ∧
    ∀ p, S.shell p ≠ 0 → ∃ z, S.point p = S.prediction z := by
  constructor
  · intro hz
    refine ⟨residual_zero H hz, ?_⟩
    intro p hp
    have hm := le_antisymm (((parts_le H).2.1 p).trans_eq hz) (miss_nonneg H p)
    have hm1 : S.mass p = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hp)).symm
    have hn : (∑ z, S.weight p z) ≠ 0 := ne_of_eq_of_ne hm1 one_ne_zero
    obtain ⟨z, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨z, hit_exact H hz h⟩
  · rintro ⟨hr, he⟩
    have full (p : P) (hp : S.shell p ≠ 0) :
        ∃ z, S.point p = S.prediction z ∧ S.weight p z = 1 := by
      obtain ⟨z, hz⟩ := he p hp
      exact ⟨z, hz, flat H ((dist_eq_zero.mpr hz).trans_le H.positive.le)⟩
    have hm (p : P) : S.miss p = 0 := by
      by_cases hp : S.shell p = 0
      · rw [miss, hp, zero_mul]
      obtain ⟨z, _, hz⟩ := full p hp
      rw [miss, mass_eq H (ne_of_eq_of_ne hz one_ne_zero), hz, sub_self, mul_zero]
    have hd (p : P) (z : Z) : S.defect p z = 0 := by
      by_cases hp : S.weight p z = 0
      · rw [defect, hp, zero_mul]
      obtain ⟨w, hw, hfull⟩ := full p
        (ne_of_eq_of_ne (shell_one H (support_inside H hp)) one_ne_zero)
      rw [label_unique H hp (ne_of_eq_of_ne hfull one_ne_zero), defect, hw, dist_self,
        zero_pow (by decide : 4 ≠ 0), mul_zero]
    simp [penalty, frameError, hr, hm, hd]

omit H in
/-- Smoothness in any finite-dimensional parametrization with smooth
squared distances and frame residuals. The radii are fixed. -/
theorem penalty_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → Scene E P Z K) (e r b : ℝ)
    (he : ∀ v, (f v).ε = e) (hr : ∀ v, (f v).R = r) (hb : ∀ v, (f v).outer = b)
    (hframe : ∀ k, ContDiff ℝ ∞ (fun v => (f v).residual k))
    (hroot : ∀ p, ContDiff ℝ ∞ (fun v => dist ((f v).point p) (f v).root ^ 2))
    (hd : ∀ p z, ContDiff ℝ ∞ (fun v => dist ((f v).point p) ((f v).prediction z) ^ 2)) :
    ContDiff ℝ ∞ (fun v => (f v).penalty) := by
  have hw (p : P) (z : Z) : ContDiff ℝ ∞ (fun v => (f v).weight p z) := by
    simp only [weight, he]
    exact (cutoff_smooth e (2*e)).comp (hd p z)
  have hs (p : P) : ContDiff ℝ ∞ (fun v => (f v).shell p) := by
    simp only [shell, hr, hb]
    exact (cutoff_smooth r b).comp (hroot p)
  unfold penalty
  apply ContDiff.add
  · apply ContDiff.add
    · unfold frameError
      exact (ContDiff.sum fun k _ => (hframe k).pow 2).pow 2
    · unfold miss mass
      exact ContDiff.sum fun p _ => (hs p).mul (contDiff_const.sub
        (ContDiff.sum fun z _ => hw p z))
  · unfold defect
    apply ContDiff.sum
    intro p _
    apply ContDiff.sum
    intro z _
    apply (hw p z).mul
    simpa only [← pow_mul, show (2:ℕ) * 2 = 4 from rfl] using (hd p z).pow 2

end Scene
end
end PairLab.FlatWindows
