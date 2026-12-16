import Gibbs.Signals.Witness

/-! # When a translated diagonal Hamiltonian is an admissible exterior change -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
variable {D E : Energy (Bits Λ)}

lemma card_shift (A B : Region d) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have l : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1
  have e : (A ∆ B).card = (A \ B).card + (B \ A).card := card_union_of_disjoint l
  have h := card_sdiff_add_card_inter A B
  have k := card_sdiff_add_card_inter B A
  rw [inter_comm] at k
  omega

lemma change_value (Z : Code Λ) (K : ℝ) (s u : Bits Λ) :
    K * (Z.read (s ⊻ u)).card - K * (Z.read (s ⊻ zeros _)).card =
      K * ((Z.read u).card - 2 * ((Z.read s) ∩ (Z.read u)).card) := by
  rw [Z.plus,Parity.add_zero]
  have q : ((Z.read s ∆ Z.read u).card:ℝ) + 2*(Z.read s ∩ Z.read u).card =
      (Z.read s).card + ((Z.read u).card:ℝ) := by exact_mod_cast card_shift (Z.read s) (Z.read u)
  rw [show ((Z.read s ∆ Z.read u).card:ℝ) =
    (Z.read s).card + ((Z.read u).card:ℝ) - 2*(Z.read s ∩ Z.read u).card from
      eq_sub_of_add_eq q]
  ring

lemma off (h : D.mat = cost Z K (zeros Λ))
    (g : ∀ s t, AgreeOff X s t → Z.read s ∩ Z.read u = Z.read t ∩ Z.read u)
    (i : X ⊆ Λ) (A : Op (Bits X)) :
    Commute ((changed Z K u).mat - D.mat) (localOp i A) := by
  rw [Commute,SemiconjBy,changed_mat,h,cost,cost,op,op,diagonal_sub]
  ext s t : 1
  rw [diagonal_mul,mul_diagonal,localOp_entry]
  split
  next j =>
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub,change_value,change_value,g s t j,mul_comm]
  next => rw [mul_zero,zero_mul]

theorem exterior (h : D.mat = cost Z K (zeros Λ))
    (g : ∀ s t, AgreeOff X s t → Z.read s ∩ Z.read u = Z.read t ∩ Z.read u) :
    ∃ B : Exterior Λ X, ∀ A, B.value D A = (changed Z K u).gibbs.mean A := by
  let E := changed Z K u
  let L := leftOp (Bits Λ) (Bath 0)
  let B : Exterior Λ X :=
    ⟨0,L (E.mat-D.mat),embed_hermitian _ (E.hermitian.sub D.hermitian),
      fun i A => (off h g i A).map L⟩
  refine ⟨B,fun A => E.bath_test ?_ A⟩
  rw [Exterior.energy_mat]
  change L D.mat + L (E.mat-D.mat) = L E.mat
  rw [← map_add,add_sub_cancel]


end Gibbs.Signals
