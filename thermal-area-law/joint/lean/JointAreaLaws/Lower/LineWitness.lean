import JointAreaLaws.Lower.Readers

/-! A physical chain of N = 2^m registers with mutual information at
least N/10 across a single cut. The strength cost is O(N² m³). -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Real CkgGap Finset
open scoped ComplexOrder
variable {m n k : ℕ} [NeZero m]

theorem information_arithmetic {N x : ℝ} (hn : 256 ≤ N) (hx : x ≤ 4 + N/1000) :
    N / 10 ≤ N / 2 * log (3/2) - x * log 3 - log 2 := by
  have h₁ : (1:ℝ)/3 ≤ log (3/2) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3/2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have h₃ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₄ : x * log 3 ≤ (4+N/1000)*2 :=
    mul_le_mul hx (by linarith) (log_nonneg (by norm_num)) (by linarith)
  nlinarith

theorem chain_information (hn : n+1 = 2^m) (hk : n+1 = 2*k) (hN : 256 ≤ n+1)
    (E : Energy (Space m n)) (he : E.mat = (cooling m n:ℂ) • ham m n) :
    (n+1:ℝ) / 10 ≤ (chain m n).mi E.gibbs (cut m n k) := by
  obtain ⟨L,R,hl,hr,hL,hR⟩ := half_readers hn hk
  let s := splitCut m n k
  have hp : (E.gibbs.relabel s).mat.PosDef := by
    rw [State.relabel_mat]; exact matReindex_posDef _ (pd_state E.faithful)
  have hc : Fintype.card (Bits m) = n+1 := by simp [Bits,hn]
  have hd : (∑ x, (diag (left (E.gibbs.relabel s)) x - observed E.gibbs s (code m n) x)) *
      (3:ℝ)^Fintype.card (Bits m) ≤ 1 := by
    rw [observed_loss,hc]
    exact thermal_illegal hn E he
  have h := address_information _ hp L R hl hr _ (observed_nn _ _ _)
    (observed_le _ _ _) (western_symmetry E he hL) hd
  rw [hc] at h
  push_cast at h
  exact (information_arithmetic (by exact_mod_cast hN) (expected_vacancies E he hn hk hL hR)).trans h

def budgetFor (m : ℕ) := 132*100000000000000*((2:ℝ)^m)^2*(2*(m:ℝ))^3

theorem witness (m : ℕ) (hm : 8 ≤ m) (b : ℝ) (hb : budgetFor m ≤ b) :
    ∃ (Λ : Box 1 128) (H : Λ.Local 2 b) (A : Λ.Region),
      Λ.boundary A = 1 ∧ (2:ℝ)^m / 10 ≤ Λ.mi H.σ A := by
  letI : NeZero m := ⟨by omega⟩
  let n := 2^m - 1
  let k := 2^(m-1)
  have hn : n+1 = 2^m := Nat.sub_add_cancel (by positivity : 0 < (2:ℕ)^m)
  have hk : n+1 = 2*k := by
    rw [hn,show m = m-1+1 from by omega,pow_succ']
  have hN : 256 ≤ n+1 := hn.symm ▸ (show (2:ℕ)^8 ≤ 2^m from Nat.pow_le_pow_right (by decide) hm)
  have hR : (n+1:ℝ) = 2^m := by exact_mod_cast hn
  have h : 132*cooling m n ≤ b := by
    unfold cooling rate cube
    rw [hR]
    exact le_trans (le_of_eq (by unfold budgetFor;ring : _ = budgetFor m)) hb
  obtain ⟨H,hH⟩ := ham_local m n (cooling_pos _ _).le h
  exact ⟨chain m n,H,cut m n k,cut_size m hk,hR ▸ chain_information hn hk hN H.E hH⟩

end JointAreaLaws.Lower.Tape
