module

public import PairLab.Potential
public import PairLab.Range

@[expose] public section

/-!
Finite-range, distance-invariant kernels on ordered anchored lists in real space.
The anchor is the first particle and is included in the order. A distinct-site
condition or a combinatorial weight can be encoded in K. The metric is the
Euclidean metric in the basis of the three orthogonal lattice vectors.
-/
namespace PairLab.Physical
open Geometry
noncomputable section

def DistanceKernel (K : List Space → ℝ) : Prop :=
  ∀ {A : Type} (L : List A) (u v : A → Space),
    (∀ a ∈ L, ∀ b ∈ L, sqLength crystalGram (u a - u b) =
      sqLength crystalGram (v a - v b)) → K (L.map u) = K (L.map v)

variable {K : List Space → ℝ} {k : ℕ} {R : ℝ}

theorem kernel_invariant (symm : DistanceKernel K) (g : Lattice → Lattice) (fix : g 0 = 0)
    (h : ∀ u v, sqLength crystalGram (embed (g u - g v)) =
      sqLength crystalGram (embed (u - v))) (L : List Lattice) :
    kernelCoeff K (L.map g) = kernelCoeff K L := by
  have zero (r : Lattice) : g r = 0 ↔ r = 0 := by
    refine ⟨fun hr => ?_, fun hr => hr.symm ▸ fix⟩
    have axes := axes_of_equal_length crystalGram_independent (h r 0)
    funext i
    have ha := axes i
    simp [hr,fix] at ha
    change r i = 0
    exact (mul_self_eq_zero.mp (by rw [← sq]; exact ha.symm))
  have head : (L.map g).head? = some 0 ↔ L.head? = some 0 := by
    cases L <;> simp [zero]
  have he : K ((L.map g).map embed) = K (L.map embed) := by
    rw [List.map_map]
    apply symm
    intro a _ b _
    simpa only [Function.comp_apply, embed_sub] using h a b
  simp only [kernelCoeff, head, he]

def restrictKernel (h : KernelRange K k R) (symm : DistanceKernel K) : Potential where
  coeff := kernelCoeff K
  terms := kernelTerms h
  support := mem_kernelTerms h
  invariant := kernel_invariant symm

/-- Per-particle energy of the anchored, ordered kernel. A site may occur more than once. -/
def kernelEnergy (h : KernelRange K k R) (δ : Bool) : ℝ :=
  perParticle (fun i : kernelTerms h => kernelCoeff K i.val)
    (fun i : kernelTerms h => i.val) δ

theorem kernel_tie (h : KernelRange K k R) (symm : DistanceKernel K) (small : k ≤ 31) :
    kernelEnergy h false = kernelEnergy h true :=
  no_selection (restrictKernel h symm) fun L hL => (kernelTerms_length h L hL).trans small

theorem kernel_order (h : KernelRange K k R) (symm : DistanceKernel K)
    (sep : kernelEnergy h false ≠ kernelEnergy h true) : 32 ≤ k := by
  by_contra! hlt
  exact sep (kernel_tie h symm (Nat.le_of_lt_succ hlt))

theorem lower_bound :
    (¬ ∃ f : Occupied false ≃ Occupied true, ∀ u v,
      sqLength crystalGram (embed (u.val - v.val)) =
        sqLength crystalGram (embed ((f u).val - (f v).val))) ∧
    (0 < particles false ∧ particles false = particles true) ∧
    (∀ (F : List Space → ℝ) (n : ℕ) (B : ℝ) (h : KernelRange F n B),
      DistanceKernel F → kernelEnergy h false ≠ kernelEnergy h true → 32 ≤ n) :=
  ⟨not_congruent spatial_action, ⟨positive_particles false, same_particles⟩,
    fun _ _ _ h => kernel_order h⟩

end
end PairLab.Physical
