import Gibbs.Direct.Quadratic

/-! # The canonical purification has zero patch energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}

lemma canon_root [Nonempty μ] (D : Energy μ) :
    D.gibbs.eval sqrt = (((sqrt D.Z)⁻¹:ℝ):ℂ) • D.root := by
  have y (a : ℝ) : sqrt (exp a) = exp (a/2) := by
    rw [←sqrt_sq (exp_pos (a/2)).le,sq,←exp_add,add_halves]
  rw [State.eval,Energy.root,Energy.fromBasis,CKG.W,←Matrix.smul_mul,
    ←Matrix.mul_smul,←diagonal_smul]
  congr 3
  funext i
  change (sqrt (exp (-D.E i) / D.Z):ℂ) =
    (((sqrt D.Z)⁻¹:ℝ):ℂ) * (exp (-D.E i/2):ℂ)
  rw [Real.sqrt_div (exp_nonneg _),y,div_eq_mul_inv,mul_comm,Complex.ofReal_mul]

lemma mode_vanish [Nonempty μ] (D : Energy μ) (P : Op μ) (k : μ × μ) :
    Rows.modes D P (D.gibbs.eval sqrt) k = 0 := by
  rw [Rows.modes,Rows.residual,canon_root,Matrix.mul_smul,Matrix.smul_mul,
    Energy.move_root,smul_comm,Rows.half,sub_self]

lemma seed_vanish [Nonempty μ] (D : Energy μ) (P : Op μ) :
    Rows.energy D P (D.gibbs.eval sqrt) = 0 := by
  rw [Rows.energy,Rows.cost_eval]
  simp [mode_vanish,Rows.pairing]

lemma patch_vanish (H : Sample d) (S : Region d) :
    Rows.patch H.energy S (H.target.eval sqrt) = 0 := by
  simp [Rows.patch,Sample.target,seed_vanish]

lemma penalty_zero (u : Test H i L η) (p : L.PosSemidef) (S : Region d) (b : ℝ) :
    penalty H S L b * (reference H).mat = 0 := by
  have x := pure_purification H.target
  have q := kills p x u.2.2.1
  have y := kills (Parent.region_psd H.energy S) x
    (show wt (reference H) (Parent.region H.energy S) = 0 by
      exact (Parent.region_mean H.energy S (vector_doubled H.target (Parent.idOp _))).trans
        (patch_vanish H S))
  rw [penalty,Matrix.sub_mul,Matrix.smul_mul,q,y,smul_zero,sub_zero]

end Direct
end Gibbs
