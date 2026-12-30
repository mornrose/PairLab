module

public import PairLab.PairCell
public import PairLab.SupportSum
public import PairLab.MetricInvariance

@[expose] public section

namespace PairLab.MatchPair
open EuclideanPair Geometry Cluster Packing Periodize
open scoped Classical
noncomputable section

variable {I Λ : Type} [AddCommGroup Λ] (C : Cell I Λ E) {n : ℕ}

def Links (T : Support I Λ) (y : Positions n) :=
  ∃ (t : Λ) (e : Fin n ≃ ↥T),
    ∀ j, pos (embed (y j)) = C.y (e j).val + C.shift t

def lift (K : KernelLaw.Kernels E) (n : ℕ) : Cluster.Kernel n :=
  fun x => K n (pos ∘ x)

def Full (C : Cell I Λ E) (δ : Bool) :=
  ∀ v : E, (∀ y, y ∈ X δ ↔ y + v ∈ X δ) ↔ ∃ t, C.shift t = v

end
end PairLab.MatchPair
