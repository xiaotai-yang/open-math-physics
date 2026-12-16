import Gibbs.Envelope.Input

/-! # Local logarithmic correction with its full trace bound -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

structure Adjust (C : ι → Op μ) (D : ι → Op κ) (w : ι → ℝ)
    (Y : Matrix μ κ ℂ) (B G : Op μ) : Prop where
  base : 0 ≤ B
  lower : B ≤ G
  defect_le : defect C D w Y ≤ G
  stable : map C w (Y*Yᴴ+G) ≤ Y*Yᴴ+G
  trace : mass G ≤ 4*(∑ i, w i * matHsNorm (dif C D Y i)^2) + 2*mass B

theorem correction (k : ∀ i, 0 ≤ w i) (u : load C w ≤ 1/2) (v : load D w ≤ 1/2)
    (Y : Matrix μ κ ℂ) (p : 0 ≤ B) : ∃ G, Adjust C D w Y B G := by
  have e : 0 ≤ defect C D w Y := sum_nonneg fun i _ =>
    scale (k i) (posSemidef_self_mul_conjTranspose (dif C D Y i)).nonneg
  have f : 0 ≤ (2:ℂ) • defect C D w Y := by rw [two_smul];exact add_nonneg e e
  have h := half k u
  obtain ⟨G,l,g,m⟩ := fixed h (add_nonneg f p)
  have z := h.pos _ l
  refine ⟨G,p,?_,?_,?_,?_⟩
  · exact (le_add_of_nonneg_left f).trans ((le_add_of_nonneg_right z).trans_eq g.symm)
  · rw [two_smul] at g
    exact (le_add_of_nonneg_right e).trans ((le_add_of_nonneg_right p).trans
      ((le_add_of_nonneg_right z).trans_eq g.symm))
  · rw [map_add]
    apply (add_le_add (input k v C Y) (le_refl (map C w G))).trans
    rw [add_comm _ (Y*Yᴴ),add_assoc]
    exact add_le_add le_rfl
      ((add_le_add (le_add_of_nonneg_right p) le_rfl).trans_eq g.symm)
  apply m.trans_eq
  rw [add,←Complex.ofReal_ofNat,mass_scale,defect_mass]
  ring

end Gibbs.Envelope
