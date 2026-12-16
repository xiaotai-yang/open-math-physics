import Gibbs.Smear.Change

/-! # Comparison of test families on the same amplitude -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]
open CompactChange FinitePatch Expense
variable {G : Layout d} {H : Sample d} {F : Family d}
  {U : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {M Q : H.sites → Op (Block H)} {V : Op H.Space}
  {u : ℝ}


def grams (H : Sample d) (M : H.sites → Op (Block H)) := fun i => (M i)ᴴ * M i

def constant (d q : ℕ) (a u : ℝ) :=
  (Nearest.factor q*(a*u)*Weight.budget d)^2

lemma normalized (f : Direct.Frame w₀ U (reference H) τ C c)
    (t : ∀ i : H.sites, Readout w₀ U τ i.val (Q i))
    (k : Renders (Alignment.vec V) σ) (b : Contract.Good d q C c u) (l : step d ≤ q)
    (h : ∀ i : H.sites, Tiny (FinitePatch.base d) i.val q a (M i))
    (g : ∀ i, M i * (reference H).mat = 0) :
    count H (grams H M) V ≤ constant d q a u * count H Q V := by
  let X : State ((plus G).V H.sites) := input U f.unit σ τ
  let L := fun i => back U (leftOp _ (G.V H.sites) (M i))
  have h₀ : ∀ i : H.sites, Tiny (plus G) i.val q (a*u) (L i) :=
    fun i => b (Direction.pulls f.unit f.quasi f.coeff) (Moment.left G (h i))
  have g₀ : ∀ i : H.sites, L i * Reduction.vacuum H w₀ = 0 :=
    fun i => neutral f.unit f.out (g i)
  have y : count H Q V = totalCost w₀ X := by
    rw [Expense.count_eq f t k]
    exact (sum_coe_sort H.sites (fun x => wt X (miss w₀ H.sites {x}))).symm
  rw [y]
  refine le_trans (le_of_eq ?_) (family w₀ X l L h₀ g₀)
  unfold count
  refine sum_congr rfl fun i _ => ?_
  exact (congrArg Complex.re (k.mean (grams H M i))).symm.trans
    ((amp_sq σ (M i)).symm.trans (native f.unit σ τ (M i)).symm)

end Gibbs.Smear
