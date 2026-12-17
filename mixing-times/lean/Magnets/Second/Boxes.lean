import Magnets.Second.Shift
import Magnets.Device.Derivative

/-! # Conditions on a set of parallel quadratic devices -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}

variable {loc : ι → Site d} {W₀ : ι → Op (Bits Λ)}

variable {G : Λ → Λ → Prop} {m δ : ℝ}

namespace Second

structure Boxes (c : Cells Λ Q) (X Y : Region d)
    (S : Finset ι) (loc : ι → Site d) (Z : ι → Region d)
    (P V B : ι → Op (Bits Λ)) (r : ℕ) (m : ℝ) : Prop where
  grow : X ⊆ Y
  inside : Y ⊆ c.blocks Q
  maps : ∀ i ∈ S, loc i ∈ Q
  apart : Apart S Z
  used : ∀ i ∈ S, Z i ⊆ Y
  area : ∀ i ∈ S, Z i ⊆ c.blocks (patch Q r (loc i))
  fresh : ∀ i ∈ S, Supported (c.part (loc i) ∩ (Y \ X)) (P i)
  suppP : ∀ i ∈ S, Supported (Z i) (P i)
  suppV : ∀ i ∈ S, Supported (Z i) (V i)
  suppB : ∀ i ∈ S, Supported (Z i) (B i)
  ne : ∀ i ∈ S, P i ≠ 0
  data : ∀ i ∈ S, Data (P i) (V i) (B i) m

namespace Boxes
variable (p : Boxes c X Y S loc D₀ P A₀ B₀ r m)
include p

lemma penalties : Penalties c S loc (Y \ X) D₀ (fun i => 1 - P i) P := by
  refine ⟨p.maps,p.apart,fun _ j => (p.used _ j).trans
    (p.inside.trans (c.inside (Subset.refl _))),fun _ j => (Supported.one _).sub (p.suppP _ j),
    p.suppP,fun _ j => (Supported.one _).sub (p.fresh _ j),
    fun _ j => (p.data _ j).gap,?_⟩
  intro i j
  exact ground_from (p.data _ j).proj (p.ne _ j)
    (by rw [Matrix.sub_mul,Matrix.one_mul,(p.data _ j).proj.sq,sub_self])

lemma layer (δ : ℝ) : Layer S D₀ (fun i => rot (P i) (A₀ i) δ) := by
  refine ⟨p.apart,fun i j => ?_,fun _ j => (p.data _ j).plain δ⟩
  have q := (p.suppV _ j).mul (p.suppP _ j)
  exact pulse_support (q.sub (supported_star q)) _ _

lemma circuit (δ : ℝ) : Circuit c Y (r+r) (p.layer δ).gate := by
  apply (p.layer δ).circuit p.inside p.used
  intro i j x k h
  refine c.spread patch_sub ?_ (p.area i j) k h
  exact fun _ t _ u => (mem_patch.mp t).2.symm.trans (mem_patch.mp u).2

lemma energy_support (i : ι) (j : i ∈ S) (δ a : ℝ) :
    Supported (D₀ i) (physical (P i) (A₀ i) δ a) :=
  (((Supported.one _).sub (p.suppP i j)).add ((p.suppV i j).scale _)).scale _

lemma error_support (δ a : ℝ) (i : ι) (j : i ∈ S) :
    Supported (c.blocks (patch Q r (loc i))) (error (P i) (A₀ i) (B₀ i) δ a) := by
  have t := turn_support ((p.layer δ).supp i j) (p.energy_support i j δ a)
  exact ((t.sub (((Supported.one _).sub (p.suppP i j)).scale _)).sub
    (p.suppB _ j)).weaken (p.area i j)

end Boxes
end Second
end Chiral
end Magnets
