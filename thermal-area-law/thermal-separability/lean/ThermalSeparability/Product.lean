import ThermalSeparability.Hot.Block

/-! Products of possibly unnormalized local vectors and their restrictions. -/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {D d : ℕ} {Λ : Box D d} (v : Factors Λ) (S : Λ.Region)

def piece (i : Λ.Basis S) : ℂ := ∏ x : ↥S, v x.val (i x)

def partialWord := Λ.lift S (ket (piece v S))

theorem piece_read (i : Λ.Config) :
    piece v S ((Λ.split S).symm i).1 = ∏ x ∈ S, v x (i x) := by
  exact (S.prod_subtype (p := fun x => x ∈ S) (fun _ => Iff.rfl)
    (fun x => v x (i x))).symm

theorem piece_pack (i : Λ.Basis S) (j : Λ.Basis Sᶜ) :
    word Λ v (Λ.split S (i,j)) = piece v S i * piece v Sᶜ j := by
  let c := Λ.split S (i,j)
  have e : ((Λ.split Sᶜ).symm c).1 = j := by
    funext k
    exact Λ.split_out i j k.val (mem_compl.mp k.property)
  rw [word, ← prod_mul_prod_compl S, ← piece_read, ← piece_read]
  simp only [Equiv.symm_apply_apply, show ((Λ.split Sᶜ).symm (Λ.split S (i,j))).1 = j from e]

theorem piece_pair {A C : Λ.Region} (h : A ∪ C = S) (hd : Disjoint A C)
    (i : Λ.Basis A) (j : Λ.Basis C) :
    piece v S (Λ.partition h hd (i,j)) = piece v A i * piece v C j := by
  let c := Λ.split S (Λ.partition h hd (i,j), fun _ => 0)
  have hA : ((Λ.split A).symm c).1 = i := by
    funext k
    dsimp [c]
    change Λ.split S _ k.val = _
    rw [Λ.split_in _ _ _ (h ▸ mem_union_left _ k.property)]
    exact dif_pos k.property
  have hC : ((Λ.split C).symm c).1 = j := by
    funext k
    change Λ.split S _ k.val = _
    rw [Λ.split_in _ _ _ (h ▸ mem_union_right _ k.property)]
    exact dif_neg (disjoint_right.mp hd k.property)
  have hS : ((Λ.split S).symm c).1 = Λ.partition h hd (i,j) := by simp [c]
  have eq := piece_read v S c
  rw [hS] at eq
  rw [eq, ← hA, ← hC, piece_read, piece_read]
  exact h ▸ Finset.prod_union hd

theorem ket_tensor {α β γ : Type} (e : α × β ≃ γ) (u : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
    (hz : ∀ i j, z (e (i,j)) = u i * w j) :
    (ket z).submatrix e e = ket u ⊗ₖ ket w := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [ket, submatrix_apply, vecMulVec_apply, Pi.star_apply, hz, StarMul.star_mul,
    kroneckerMap_apply]
  ring

theorem partialWord_pair {A C : Λ.Region} (h : A ∪ C = S) (hd : Disjoint A C) :
    partialWord v S = partialWord v A * partialWord v C := by
  unfold partialWord
  rw [← lift_pair h hd, ← ket_tensor _ _ _ _ (piece_pair v S h hd)]
  simp [submatrix_submatrix]

theorem partialWord_univ : partialWord v univ = ket (word Λ v) := by
  ext i j : 1
  simp [partialWord, Box.lift_apply, ket, vecMulVec_apply, piece_read, word]

theorem partialWord_empty : partialWord v ∅ = 1 := by
  have e : ket (piece v ∅) = 1 := by
    ext a b : 1
    simp [ket, vecMulVec_apply, piece, one_apply, Subsingleton.elim a b]
  unfold partialWord
  rw [e]
  exact map_one (Λ.alg ∅)

theorem partialWord_congr {w : Factors Λ} (h : ∀ x ∈ S, v x = w x) :
    partialWord v S = partialWord w S := by
  suffices piece v S = piece w S by rw [partialWord, this]; rfl
  funext i
  exact prod_congr rfl fun x _ => congrFun (h x.val x.property) _

end ThermalSeparability
