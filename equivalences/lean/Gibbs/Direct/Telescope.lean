import Gibbs.Direct.Layers

/-! # A signed local error is bounded by the total failure probability -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
variable {M : ℕ} {z : Site d} {e : ℕ → ℝ} {U₀ : Λ → Op (D.V Λ)}

def Admissible (d M : ℕ) (a : ℝ) (e : ℕ → ℝ) : Prop :=
  0 ≤ a ∧ (∀ r ≥ M, 0 ≤ e r ∧ e (r+1) ≤ e r) ∧
    ∀ N : ℕ, a*vol d M + ∑ r ∈ range N, 8*e (M+r)*vol d (M+r+1) ≤ 1/2

lemma final_level (b : ∀ z : Λ, Around v (U₀ z) z.val M a e) (ω : State (D.V Λ)) :
    ∃ N, level v ω U₀ (M+N) = ∑ z : Λ, wt ω (U₀ z) := by
  choose n h using fun z : Λ => hood_all Λ (singleton_nonempty z.val)
  refine ⟨Finset.univ.sup n,sum_congr rfl fun z _ => ?_⟩
  have k : n z ≤ M + Finset.univ.sup n :=
    (le_sup (f := n) (mem_univ z)).trans (Nat.le_add_left _ _)
  rw [each,h z _ k,cut_full (b z).herm (b z).zero]

theorem telescope (b : ∀ z : Λ, Around v (U₀ z) z.val M a e)
    (p : Admissible d M a e) (ω : State (D.V Λ)) :
    ∑ z : Λ, wt ω (U₀ z) ≤ 1/2*losses v ω := by
  obtain ⟨N,g⟩ := final_level b ω
  have h (r : ℕ) (_ : r ∈ range N) :
      level v ω U₀ (M+(r+1))-level v ω U₀ (M+r) ≤
        8*e (M+r)*vol d (M+r+1)*losses v ω := by
    obtain ⟨q,j⟩ := p.2.1 _ (Nat.le_add_right M r)
    rw [←Nat.add_assoc]
    exact next_level b ω (Nat.le_add_right _ _) q j
  have k := sum_le_sum h
  rw [sum_range_sub (fun r => level v ω U₀ (M+r)),g,Nat.add_zero,←sum_mul] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.2.2 N) (losses_nonneg v ω))
  rw [add_mul]
  linarith [first_level b p.1 ω]

end Direct
end Gibbs
