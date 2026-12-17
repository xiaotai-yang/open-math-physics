import Magnets.Stock.Buffer
import Magnets.Block.Regime

/-! # Reduction to a deterministic simulation by nearest-neighbour exchanges

The cell size and the two radii are fixed before specifying the target
accuracy. Only the weight bound can depend on the accuracy.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open AxisOrder
variable [Nonempty Λ] {w₀ w₁ : Edge d → ℝ} {z₀ : ℂ}

open Filter
attribute [local instance] box_nonempty

def Synthesis (L M s r : ℕ) :=
  ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 ≤ b ∧
    ∀ (n k : ℕ), L*(n+1) ≤ k → ∀ (N : ℕ) (a : Site 2), cube a k ⊆ box 2 N →
      ∃ (c : Cells (box 2 N) (box 2 n)) (X : Region 2) (A : Op (Bits (box 2 N))),
        Buffered (c.blocks (box 2 n)) (cube a k) ∧
        (∀ x ∈ box 2 n, (c.part x).card ≤ M) ∧
        Step c c.pins X (model c K) A s ε ∧ Stock c Adjacent r b A

theorem of_synthesis (l : 0 < L) (p : Synthesis L M s r) : SubcriticalHeisenberg := by
  let K := max 1 (Normal.strength 2)
  have u : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨m,n,g⟩ := metrics 2 (s+r) (max M (expansion 2 (s+r) M))
  obtain ⟨a,z,i⟩ := Normal.tolerance K m
  obtain ⟨b,k,h⟩ := p K u (a/2) (by positivity)
  let δ := a/2/(bill 2 r M+1)
  have j := bill_nn 2 r M
  have o : 0 < δ := by unfold δ;positivity
  have t : a/2+bill 2 r M * δ ≤ a := by
    have e : δ * (bill 2 r M + 1) = a/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  apply of_patterns (M:=m) l (show 0 ≤ (((2*r+1)^2:ℕ):ℝ)*b by positivity) o
  refine Eventually.of_forall fun n₀ k₀ s₀ N τ μ => ?_
  obtain ⟨c,X,A,e,v,q,y⟩ := h n₀ k₀ s₀ N τ μ
  obtain ⟨w,w₀,f⟩ := q.choose_edges y v k o.le
  refine ⟨retain c r,(retain_sub c r).trans (axial_mono e.sub),w,w₀,fun β W t₀ h₀ j₀ r₀ => ?_⟩
  let F := fun e => β*j₀ e/4
  obtain ⟨V,d,h'⟩ := e.split t₀ h₀ F
  have a₀ : (squareSample N β W j₀).energy.mat = net (box 2 N) W F :=
    raw _ (AxisOrder.sub_internal t₀) _ _
  exact ((f F r₀).loosen le_rfl t).ordered v ((le_max_left _ _).trans n)
    ((le_max_right _ _).trans n) g u.le (le_max_right _ _) i (a₀.trans d) h'
    ((congrArg Lee.Plain a₀).mpr (net_plain _ _ _)) le_rfl

end Chiral
end Magnets
