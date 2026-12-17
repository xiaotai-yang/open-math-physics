import Magnets.Ring.Prepare
import Magnets.Ring.Test

/-! # A fixed observable outside the annular algebra -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}

def insertTest (ρ : State (Bits Λ)) (i : S ⊆ Λ) (P : Op (Bits Λ)) : Test (Bits S) where
  toFun Y := ρ.mean (P * localOp i Y)
  map_add' B C := by simp only [map_add,Matrix.mul_add,State.mean_add]
  map_smul' z B := by simp only [map_smul,Matrix.mul_smul,State.mean_smul,
    RingHom.id_apply,smul_eq_mul]

lemma insert_eq (ρ : State (Bits Λ)) (i : S ⊆ Λ) (P : Op (Bits Λ)) (Y : Op (Bits S)) :
    insertTest ρ i P Y = ρ.mean (P * localOp i Y) := rfl

lemma insert_real (ρ : State (Bits Λ)) (h : P.IsHermitian) (k : Central S P)
    (i : S ⊆ Λ) : RealTest (insertTest ρ i P) := by
  intro Y
  rw [insert_eq,insert_eq,← Complex.star_def,← State.mean_star,conjTranspose_mul,
    h.eq,← embed_star,(k.commutes i _).eq]

lemma joint_comm_eq (p : Commute P A) : A ◇ₘ P = P*A := by
  rw [joint,p.eq,← two_smul ℂ,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul]

lemma joint_attach (p : Commute A P) (B : Op (Bits Λ)) :
    A ◇ₘ (P*B) = P*(A ◇ₘ B) := by
  rw [joint,joint,Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc A,p.eq,
    Matrix.mul_assoc,Matrix.mul_assoc]

lemma ward_test {Y : Op (Bits Λ)} (b : ‖induced D A - Y‖ ≤ ε) :
    IBP D.gibbs.meanMap.toLinearMap ε (A,Y) := by
  intro B
  change ‖D.gibbs.mean (Y ◇ₘ B) - D.gibbs.mean (A ◃ₘ B)‖ ≤ _
  rw [ward_identity,norm_sub_rev,← State.mean_diff,← joint_subL]
  exact (D.gibbs.mean_bound _).trans ((norm_joint _ _).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _)))

lemma ward_insert (c : Central S P) (v : spin Λ a f ◃ₘ P = 0)
    {Y : Op (Bits S)} (b : ‖induced D (spin Λ a f) - localOp i Y‖ ≤ ε)
    (u : ε*‖P‖ ≤ δ) :
    IBP (insertTest D.gibbs i P) δ (spin S a f,Y) := by
  intro B
  have r := ward_test b (P*localOp i B)
  change ‖D.gibbs.mean (localOp i Y ◇ₘ (P * localOp i B)) -
    D.gibbs.mean (spin Λ a f ◃ₘ (P * localOp i B))‖ ≤ _ at r
  rw [joint_attach (c.commutes i Y).symm,turn_mul,v,zero_mul,zero_add,← raise_spin,
    ← raise_joint] at r
  have e := (norm_nonneg _).trans b
  apply r.trans
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) e).trans
  rw [← mul_assoc,local_iso]
  exact mul_le_mul_of_nonneg_right u (norm_nonneg _)

end Magnets.Ward
