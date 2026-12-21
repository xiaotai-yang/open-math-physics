import JointAreaLaws.Plane.Signal

/-! Nearest-neighbor Majorana Hamiltonians. Multiplying the j-th
Majorana by (-i)^j makes its commutator a real hopping matrix. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs CkgGap Matrix Finset Real
open scoped Matrix.Norms.L2Operator
variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

structure Majorana (n : ℕ) (X : Type) [Fintype X] [DecidableEq X] where
  op : Fin (n+1) → Op X
  adj : ∀ i, (op i)ᴴ = op i
  sq : ∀ i, op i * op i = 1
  anti : ∀ {i j}, i ≠ j → op i * op j = -(op j * op i)

namespace Majorana

variable (G : Majorana n X)

def wave (i : Fin (n+1)) := (-Complex.I)^i.val • G.op i

def piece (a : ℕ → ℝ) (i j : Fin (n+1)) :=
  (Complex.I/2 * forward a i j) • (G.op i * G.op j)

def energy (a : ℕ → ℝ) := ∑ i, ∑ j, G.piece a i j

theorem unit (i : Fin (n+1)) : G.op i ∈ unitary (Op X) := by
  constructor <;> rw [star_eq_conjTranspose,G.adj,G.sq]

theorem star_piece (a : ℕ → ℝ) (i j : Fin (n+1)) :
    (G.piece a i j)ᴴ = G.piece a i j := by
  by_cases h : j.val = i.val+1
  · rw [piece,conjTranspose_smul,conjTranspose_mul,G.adj,G.adj,G.anti (by omega : j ≠ i),
      smul_neg,← neg_smul]
    congr 1
    simp [forward,h];ring
  simp [piece,forward,h]

theorem hermitian (a : ℕ → ℝ) : (G.energy a).IsHermitian := by
  simp only [energy,IsHermitian,conjTranspose_sum,star_piece]

theorem piece_norm [Nonempty X] (a : ℕ → ℝ) (i j : Fin (n+1)) :
    ‖G.piece a i j‖ = ‖forward a i j‖/2 := by
  have h : ‖G.op i * G.op j‖ = 1 :=
    opNorm_unitary (mul_mem (G.unit i) (G.unit j))
  rw [piece,norm_smul,h,mul_one,norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

theorem forward_step {i j : Fin (n+1)} (h : j.val = i.val+1) (a : ℕ → ℝ) :
    G.piece a i j * G.wave i - G.wave i * G.piece a i j = forward a i j • G.wave j := by
  have ht : G.op i * G.op j * G.op i = -G.op j := by
    rw [G.anti (by omega : i ≠ j),Matrix.neg_mul,Matrix.mul_assoc,G.sq,mul_one]
  rw [piece,wave,wave,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    ht,← Matrix.mul_assoc,G.sq,one_mul,smul_smul,smul_smul,smul_neg,← neg_smul,← sub_smul,
    smul_smul,h,pow_succ]
  congr 1;ring

theorem backward_step {i j : Fin (n+1)} (h : j.val = i.val+1) (a : ℕ → ℝ) :
    G.piece a i j * G.wave j - G.wave j * G.piece a i j = forward a i j • G.wave i := by
  have ht : G.op j * (G.op i * G.op j) = -G.op i := by
    rw [← Matrix.mul_assoc,G.anti (by omega : j ≠ i),Matrix.neg_mul,Matrix.mul_assoc,G.sq,mul_one]
  rw [piece,wave,wave,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    ht,Matrix.mul_assoc,G.sq,mul_one,smul_smul,smul_smul,smul_neg,← neg_smul,← sub_smul,
    smul_smul,h,pow_succ]
  congr 1
  linear_combination -(forward a i j)*(-Complex.I)^i.val * Complex.I_sq

theorem disjoint_step {i j k : Fin (n+1)} (hi : k ≠ i) (hj : k ≠ j) (a : ℕ → ℝ) :
    Commute (G.piece a i j) (G.wave k) := by
  have he : Commute (G.op i * G.op j) (G.op k) := by
    change _ *_ = _ * _
    rw [Matrix.mul_assoc,G.anti (Ne.symm hj),Matrix.mul_neg,← Matrix.mul_assoc,
      G.anti (Ne.symm hi),Matrix.neg_mul,Matrix.mul_assoc]
    exact neg_neg _
  exact (he.smul_left _).smul_right _

theorem piece_step (a : ℕ → ℝ) (i j k : Fin (n+1)) :
    G.piece a i j * G.wave k - G.wave k * G.piece a i j =
      (if k = i then forward a i j • G.wave j else 0) +
      (if k = j then forward a i j • G.wave i else 0) := by
  by_cases h : j.val = i.val+1
  · by_cases hi : k = i
    · subst k; rw [if_pos rfl,if_neg (by omega),add_zero,G.forward_step h]
    by_cases hj : k = j
    · subst k;rw [if_neg hi,if_pos rfl,zero_add,G.backward_step h]
    rw [if_neg hi,if_neg hj,(G.disjoint_step hi hj _).eq,sub_self,add_zero]
  simp [piece,forward,h]

theorem energy_step (a : ℕ → ℝ) (k : Fin (n+1)) :
    G.energy a * G.wave k - G.wave k * G.energy a =
      ∑ j,(hopping n a).mat k j • G.wave j := by
  simp only [energy,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib,piece_step,
    sum_add_distrib,← ite_sum_zero,sum_ite_eq,mem_univ,if_true,hopping_mat,jacobi,of_apply,add_smul]

theorem anti_zero (i : Fin (n+1)) :
    G.wave i * G.wave 0 + G.wave 0 * G.wave i =
      if i = 0 then (2:ℂ) • (1:Op X) else 0 := by
  by_cases h : i = 0
  · subst i;simp [wave,G.sq,two_smul]
  rw [wave,wave,Fin.val_zero,pow_zero,one_smul,Matrix.smul_mul,Matrix.mul_smul,
    G.anti h,smul_neg,neg_add_cancel,if_neg h]

def spectral (a : ℕ → ℝ) := Energy.ofHermitian _ (G.hermitian a)

theorem endpoint [Nonempty X] {k : ℕ} (hn : n = 4*k+1) {t : ℝ} (ht : 0 < t) :
    signal n t ≤ -((G.spectral (profile n t)).gibbs.mean (G.wave (Fin.last n)*G.wave 0)).re := by
  let a := profile n t
  have h (j) := G.energy_step a j
  have e : (G.spectral a).mat = G.energy a := Energy.ofHermitian_mat _ _
  simp_rw [← e] at h
  rw [mode_correlation (G.spectral a) (hopping n a) G.wave _ _ h G.anti_zero]
  exact signal_lower hn ht

end Majorana
end JointAreaLaws.Plane
