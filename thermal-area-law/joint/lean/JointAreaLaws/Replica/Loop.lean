import JointAreaLaws.Network
import JointAreaLaws.Lower.Products

/-! Alternating sums over independent copies. Cutting one bond turns the alternating sum of the closed networks into a sum of determinants. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {k : ℕ}

def sign (σ : Perm I) : ℂ := ((Perm.sign σ:ℤ):ℂ)

theorem sign_norm (σ : Perm I) : ‖sign σ‖ = 1 := by
  unfold sign
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]

@[simp] theorem sign_identity (I : Type) [Fintype I] [DecidableEq I] :
    sign (1 : Perm I) = 1 := by simp [sign]

def alt (f : Perm I → ℂ) := ∑ σ,sign σ * f σ

def necklace (A : Op α) (T : Fin k → Op α) (σ : Perm I) :=
  ∑ s : I → Fin (k+1) → α,∏ i,
    A (s (σ i) (Fin.last k)) (s i 0) * ∏ j : Fin k, T j (s i j.castSucc) (s i j.succ)

def traceBlock (A : Op α) (T : Fin (k+1) → Op α) (y : I → α) :=
  transfer (Matrix.of fun i x => A (y i) x) (fun j : Fin k => T j.castSucc)
    (Matrix.of fun x i => T (Fin.last k) x (y i))

def unpack (k : ℕ) (α I : Type) :
    (I → Fin (k+2) → α) ≃ (I → α) × (I → Fin (k+1) → α) where
  toFun s := (fun i => s i (Fin.last _),fun i a => s i a.castSucc)
  invFun z i := Fin.snoc (α := fun _ => α) (z.2 i) (z.1 i)
  left_inv s := by
    funext i j
    cases j using Fin.lastCases <;> simp
  right_inv p := by simp

theorem opened (A : Op α) (T : Fin (k+1) → Op α) (σ : Perm I) :
    necklace A T σ = ∑ y : I → α,∏ i,traceBlock A T y (σ i) i := by
  rw [necklace,← (unpack k α I).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [traceBlock,transfer_apply,of_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [unpack,coe_fn_symm_mk,Fin.snoc_last,Fin.succ_last,
    Fin.snoc_castSucc,← Fin.castSucc_succ,mul_assoc]
  rw [show (0 : Fin (k+2)) = (0:Fin (k+1)).castSucc from rfl,Fin.snoc_castSucc]

theorem close (A : Op α) (T : Fin (k+1) → Op α) (I : Type) [Fintype I] [DecidableEq I] :
    alt (necklace A T (I := I)) = ∑ y : I → α,(traceBlock A T y).det := by
  simp only [alt,opened,Finset.mul_sum,Matrix.det_apply',sign]
  rw [sum_comm]


end JointAreaLaws.Replica
