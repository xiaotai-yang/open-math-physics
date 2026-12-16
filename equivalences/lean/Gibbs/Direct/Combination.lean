import Gibbs.Direct.Pullback

/-! # Combining nearby operators with a large positive weight -/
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
open Remote
variable {τ : State κ} {X Y : Op (μ × κ)} {η : State (G.V Λ)}
  {P₀ Q₀ : Op (D.V Λ × G.V Λ)}
variable {w : Vacuum (D.pair G)} {C : ℝ} {z : Site d}

lemma combine_local (l : Local D i W) (q : Local D i Z) (b : ℝ) :
    Local D i (W-(b:ℂ) • Z) := by
  obtain ⟨X,rfl⟩ := l
  obtain ⟨Y,rfl⟩ := q
  exact ⟨X-(b:ℂ) • Y,by rw [map_sub,map_smul]⟩

lemma combine_approx (k : 0 ≤ b) (m : ‖A‖ ≤ 1) (h : ‖A-B‖ ≤ ε) (n : ‖P‖ ≤ a)
    (p : ‖P-Q‖ ≤ δ) :
    ‖A-(b:ℂ) • P‖ ≤ 1+b*a ∧
    ‖(A-(b:ℂ) • P)-(B-(b:ℂ) • Q)‖ ≤ ε+b*δ := by
  constructor
  · apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    exact add_le_add m (mul_le_mul_of_nonneg_left n k)
  · rw [sub_sub_sub_comm,←smul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    exact add_le_add h (mul_le_mul_of_nonneg_left p k)

lemma Frame.combine (h : Frame w P₀ ω η C c) (l : Readout w P₀ η z L) (j : z ∈ Λ)
    (k : 0 ≤ b) (p : ‖W-Z‖ ≤ δ) (q : ‖W‖ ≤ a)
    (t : Local D (hood_sub : each Λ (2*r) z ⊆ Λ) W) :
    ∃ B, Local D (hood_sub : each Λ (2*r) z ⊆ Λ) B ∧ ‖B‖ ≤ 1+b*a ∧
      ‖B-(L-(b:ℂ) • Z)‖ ≤ profile d C c r+b*δ := by
  obtain ⟨A,y,n,e⟩ := h.near l j r
  exact ⟨_,combine_local (y.up (hood_mono (by omega)) hood_sub) t b,combine_approx k n e q p⟩

end Direct
end Gibbs
