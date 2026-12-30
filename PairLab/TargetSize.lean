module

public import PairLab.Characters

@[expose] public section

/-!
Counting the target translation classes in a single table layer. Distinct
classes need distinct group elements in the fiber of the table orbit map.
The action on the table and the action on points may both have kernels.
-/
namespace PairLab.TargetSize
open Characters
open scoped Classical
noncomputable section

variable {G I W β : Type*} [Group G] [Fintype G] [MulAction G I] [MulAction G W]
  [Fintype I]

def fiber (G : Type*) [Group G] [Fintype G] [MulAction G I] (x b : I → ℝ) : Finset G :=
  Finset.univ.filter fun g : G => act g x = b

theorem mem_fiber {g : G} {x b : I → ℝ} : g ∈ fiber G x b ↔ act g x = b := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem fiber_le {x b c : I → ℝ} (hb : b ∈ orbit G x) (hc : c ∈ orbit G x) :
    (fiber G x b).card ≤ (fiber G x c).card := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
  apply Finset.card_le_card_of_injOn (fun g => (t * s⁻¹) * g)
  · intro g hg
    apply mem_fiber.mpr
    rw [act_mul, mem_fiber.mp hg, ← act_mul, inv_mul_cancel_right]
  · exact fun _ _ _ _ eq => mul_left_cancel eq

theorem fiber_card_eq {x b c : I → ℝ} (hb : b ∈ orbit G x) (hc : c ∈ orbit G x) :
    (fiber G x b).card = (fiber G x c).card :=
  le_antisymm (fiber_le hb hc) (fiber_le hc hb)

theorem orbit_mul_fiber {x b : I → ℝ} (hb : b ∈ orbit G x) :
    (orbit G x).card * (fiber G x b).card = Fintype.card G := by
  calc
    _ = ∑ _ ∈ orbit G x, (fiber G x b).card := by simp
    _ = ∑ c ∈ orbit G x, (fiber G x c).card :=
      Finset.sum_congr rfl fun _ hc => fiber_card_eq hb hc
    _ = (Finset.univ : Finset G).card :=
      (Finset.card_eq_sum_card_fiberwise (f := fun g : G => act g x)
        (s := Finset.univ) (t := orbit G x)
        (fun g hg => Finset.mem_image_of_mem _ hg)).symm
    _ = _ := Finset.card_univ

/-- Also valid for an empty layer outside the target table orbit. -/
theorem orbit_mul_fiber_le (G : Type*) [Group G] [Fintype G] [MulAction G I] (x b : I → ℝ) :
    (orbit G x).card * (fiber G x b).card ≤ Fintype.card G := by
  by_cases hb : b ∈ orbit G x
  · exact (orbit_mul_fiber hb).le
  have h : fiber G x b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro g hg
    exact hb (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, mem_fiber.mp hg⟩)
  simp [h]

def image (g : G) (S : Finset W) : Finset W := S.image (fun i => g • i)

def T (G : Type*) [Group G] [MulAction G W] (key : Finset W → β) (S₀ S : Finset W) : Prop :=
  ∃ g : G, key S = key (image g S₀)

variable {key : Finset W → β} {tab : Finset W → I → ℝ} {S₀ : Finset W} {b : I → ℝ}

/-- Any indexing set can be used for the representatives, including a
subtype of the current layer. Multiple occurrences of a key count once. -/
theorem image_bound {α : Type*} {E : Finset α} (S : α → Finset W)
    (stable : ∀ A B, key A = key B → tab A = tab B)
    (equiv : ∀ (g : G) A, tab (image g A) = act g (tab A))
    (all : ∀ i ∈ E, tab (S i) = b ∧ T G key S₀ (S i)) :
    (orbit G (tab S₀)).card * (E.image (fun i => key (S i))).card ≤ Fintype.card G := by
  have sub : E.image (fun i => key (S i)) ⊆
      (fiber G (tab S₀) b).image (fun g => key (image g S₀)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ht, g, hg⟩ := all i hi
    refine Finset.mem_image.mpr ⟨g, mem_fiber.mpr ?_, hg.symm⟩
    rw [← equiv, ← stable _ _ hg, ht]
  exact (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_image_le)).trans
    (orbit_mul_fiber_le G (tab S₀) b)

theorem representatives {α : Type*} {E : Finset α} (S : α → Finset W)
    (stable : ∀ A B, key A = key B → tab A = tab B)
    (equiv : ∀ (g : G) A, tab (image g A) = act g (tab A))
    (all : ∀ i ∈ E, tab (S i) = b ∧ T G key S₀ (S i))
    (inj : Set.InjOn (fun i => key (S i)) (E : Set α)) :
    (orbit G (tab S₀)).card * E.card ≤ Fintype.card G := by
  have h := image_bound S stable equiv all
  rwa [Finset.card_image_of_injOn inj] at h

theorem target_bound {E : Finset (Finset W)}
    (stable : ∀ A B, key A = key B → tab A = tab B)
    (equiv : ∀ (g : G) A, tab (image g A) = act g (tab A))
    (all : ∀ S ∈ E, tab S = b ∧ T G key S₀ S)
    (inj : Set.InjOn key (E : Set (Finset W))) :
    (orbit G (tab S₀)).card * E.card ≤ Fintype.card G :=
  representatives id stable equiv all inj

variable [Fintype W]

def keys (G : Type*) [Group G] [MulAction G W] (key : Finset W → β)
    (tab : Finset W → I → ℝ) (S₀ : Finset W) (b : I → ℝ) : Finset β :=
  (Finset.univ.filter fun S => tab S = b ∧ T G key S₀ S).image key

theorem keys_bound
    (stable : ∀ A B, key A = key B → tab A = tab B)
    (equiv : ∀ (g : G) A, tab (image g A) = act g (tab A))
    (S₀ : Finset W) (b : I → ℝ) :
    (orbit G (tab S₀)).card * (keys G key tab S₀ b).card ≤ Fintype.card G :=
  image_bound (E := Finset.univ.filter fun S => tab S = b ∧ T G key S₀ S)
    (S₀ := S₀) (b := b) id stable equiv (fun _ h => (Finset.mem_filter.mp h).2)

end
end PairLab.TargetSize
