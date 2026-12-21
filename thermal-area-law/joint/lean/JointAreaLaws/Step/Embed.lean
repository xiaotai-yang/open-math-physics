import JointAreaLaws.Step.Side

/-! The full step consists of two endpoint gates and a list of interior factors. Its entries agree with the virtual edge expansion. -/
noncomputable section
namespace JointAreaLaws.Step
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process Channel Stitch
variable {d : ℕ} {A B X Y : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def attachL (Y B : Type) [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] (W : Fin k → Type)
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] :
    Op (X × A) →⋆ₐ[ℂ] Op (Space A B W × X × Y) :=
  (renameOp (prodComm _ _)).comp ((placeL _ _ _).comp (extend X (fstView A B W)))

def attachR (X A : Type) [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] (W : Fin k → Type)
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] :
    Op (Y × B) →⋆ₐ[ℂ] Op (Space A B W × X × Y) :=
  (renameOp (prodComm _ _)).comp ((placeR _ _ _).comp (extend Y (sndView A B W)))

def piece (A₀ : Op (X × A)) (B₀ : Op (Y × B)) (M : Op (Space A B W)) :=
  attachL Y B W A₀ + attachR X A W B₀ + leftOp _ (X × Y) M

theorem piece_eq (A₀ : Op (X × A)) (B₀ : Op (Y × B)) (M : Op (Space A B W)) :
    piece A₀ B₀ M = renameOp (prodComm _ _) (whole A₀ B₀ M) := by
  rw [piece,whole,Stitch.total,map_add,map_add]
  congr 1

theorem placement (P : Op A) (Q : Op B) (L : Op X) (R : Op Y) :
    attachL Y B W (L ⊗ₖ P) * attachR X A W (R ⊗ₖ Q) =
      matKron (pin W P Q) (matKron L R) := by
  rw [attachL,attachR,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    StarAlgHom.comp_apply,StarAlgHom.comp_apply,← map_mul,extend_pair,extend_pair,placeL_pair,
    placeR_pair,← Matrix.mul_kronecker_mul,Cells.left_eq,Cells.right_eq,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have he : onFactor (fstView A B W) P * onFactor (sndView A B W) Q = pin W P Q := by
    have hl : onFactor (fstView A B W) P = matKron (matKron P (1:Op B)) (1:Op (Layer W)) := by
      ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
      simp [onFactor_apply,fstView,matKron,one_apply,ite_and];split_ifs <;> rfl
    have hr : onFactor (sndView A B W) Q = matKron (matKron (1:Op A) Q) (1:Op (Layer W)) := by
      ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
      simp [onFactor_apply,sndView,matKron,one_apply,ite_and];split_ifs <;> rfl
    rw [hl,hr,matKron_mul,matKron_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,pin,word_id_middle]
  rw [he]
  ext ⟨c,i⟩ ⟨b,j⟩
  rw [relabel_entry,prodComm_apply,prodComm_apply];exact mul_comm _ _

def node (P : Side (Fin d) X A) (Q : Side (Fin d) Y B) (L : Terms (Space A B W))
    (z : ℂ) (T : ℕ → Scan.Level d) : Node d (Space A B W) X Y :=
  ⟨controlled L z P.inside Q.inside,P.outside,Q.outside,P.weight,Q.weight,T⟩

theorem node_gate (P : Side (Fin d) X A) (Q : Side (Fin d) Y B) (L : Terms (Space A B W))
    (z : ℂ) (T : ℕ → Scan.Level d) :
    (node P Q L z T).gate =
      attachL Y B W P.value * attachR X A W Q.value * leftOp _ (X × Y) (interior L z) := by
  simp only [Node.gate,elementary,node,Node.start,Kernel.scale,edges,controlled,
    Side.value,map_sum,map_smul,Matrix.sum_mul,Matrix.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,placement]
  rw [show leftOp _ (X × Y) (interior L z) = matKron (interior L z) (1:Op (X × Y)) from rfl,
    matKron_mul,Matrix.mul_one]
  ext i j;simp only [Matrix.smul_apply,smul_eq_mul,matKron];ring


end JointAreaLaws.Step
