import Gibbs.Register.Layout
import Gibbs.Small.Uncoupled

/-! # On-site Bell vectors form a consistent pure vacuum -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

structure Vacuum (D : Layout d) where
  state : ∀ Λ, State (D.V Λ)
  pure : ∀ Λ, Alignment.Pure (state Λ)
  read : ∀ {I Λ} (i : I ⊆ Λ), Within ((state Λ).onAlgebra (D.incl i)) (state I) 0

def Vacuum.pair {D G : Layout d} (u : Vacuum D) (v : Vacuum G) : Vacuum (D.pair G) where
  state Λ := (u.state Λ).prod (v.state Λ)
  pure Λ := product_pure (u.pure Λ) (v.pure Λ)
  read i := tensor_reads (D.incl i) (G.incl i) (u.read i) (v.read i)

lemma product_left {μ ι : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    [Fintype ι] [DecidableEq ι] (ρ : State μ) (σ : State ι) :
    Within (doubled (ρ.prod σ) (leftOp _ _)) (purification ρ) 0 := by
  apply tensor_states
  intro A B
  rw [purification,doubled_test,doubled_test,prod_sqrt,left_test,left_test,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
    σ.sqrt_square,trace_kronecker,σ.trace_mat,mul_one]
  rfl

def bell (Λ : Region d) := purification (CKG.flat (Bits Λ)).gibbs

lemma bell_local (i : I ⊆ Λ) :
    Within ((bell Λ).onAlgebra (sites i)) (bell I) 0 := by
  let D := CKG.flat (Bits I)
  let K := CKG.flat (Bits (Λ \ I))
  have a : (CKG.flat (Bits Λ)).mat = ((D.pair K).relabel (Gibbs.split i)).mat := by
    simp [Energy.pair_mat,Energy.relabel_mat,D,K]
  have b := relabel_energy (Gibbs.split i) a (e := localOp i) (f := leftOp _ _)
    (fun X => rfl)
  rw [Energy.pair_gibbs] at b
  have u : Within ((bell Λ).onAlgebra (sites i))
      (doubled (CKG.flat (Bits Λ)).gibbs (localOp i)) 0 :=
    within_of (fun X => by rw [State.onAlgebra_mean]; exact (RealForm.localOp i).both_mean _ X)
  exact Within.relax ((u.trans b).trans (product_left D.gibbs K.gibbs)) (by simp)

def zeroData (d : ℕ) : Vacuum (Layout.data d) where
  state := bell
  pure _ := pure_purification _
  read := bell_local

abbrev bank (d : ℕ) := (Layout.data d).pair (Layout.data d)
abbrev zeroBank (d : ℕ) := (zeroData d).pair (zeroData d)

end Register
end Gibbs
