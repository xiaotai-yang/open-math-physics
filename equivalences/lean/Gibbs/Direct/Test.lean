import Gibbs.Direct.Window

/-! # Low energy bounds the expectation of a localized failure test -/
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

def Test (H : Sample d) (i : I ⊆ H.sites) (L : Op (Block H)) (η : ℝ) : Prop :=
  L.IsHermitian ∧ ‖L‖ ≤ 1 ∧ wt (reference H) L = 0 ∧
    ∃ B : Op (Block H), Local (Layout.data d) i B ∧ ‖B‖ ≤ 1 ∧ ‖B-L‖ ≤ η

lemma Test.small (t : Test H i L η)
    (k : Within (ω.onAlgebra (sites i)) ((reference H).onAlgebra (sites i)) δ) :
    wt ω L ≤ δ+2*η := by
  obtain ⟨_,_,m,B,⟨X,h⟩,u,e⟩ := t
  have x : sites i X = B := h
  have q : ‖X‖ ≤ 1 := (local_norm (sites i) _).trans (x.symm ▸ u)
  have y := (k.tests X).trans (mul_le_of_le_one_right k.nonneg q)
  rw [State.onAlgebra_mean,State.onAlgebra_mean,x] at y
  have l := (ω.mean_bound (B-L)).trans e
  have w := ((reference H).mean_bound (B-L)).trans e
  rw [State.mean_diff,norm_sub_rev] at l
  rw [State.mean_diff] at w
  unfold wt at m ⊢
  have z := (Complex.re_le_norm _).trans y
  have z₁ := (Complex.re_le_norm _).trans l
  have z₂ := (Complex.re_le_norm _).trans w
  rw [Complex.sub_re] at z z₁ z₂
  linarith

def weight (d R : ℕ) (J : ℝ) (n : ℕ) := exp (Rows.energyRate d R J 1 * (n:ℝ)^2)
def penalty (H : Sample d) (S : Region d) (L : Op (Block H)) (b : ℝ) :=
  L-(b:ℂ) • Parent.region H.energy S

lemma penalty_herm (h : L.IsHermitian) (S : Region d) (b : ℝ) :
    (penalty H S L b).IsHermitian := by
  rw [penalty,Matrix.IsHermitian,conjTranspose_sub,h.eq,conjTranspose_smul,
    (Parent.region_psd _ _).isHermitian.eq,show star (b:ℂ) = (b:ℂ) from Complex.conj_ofReal _]

lemma wt_penalty (p : VectorState (Parent.idOp _) (Parent.idOp _) Z ω)
    (L : Op (Block H)) (S : Region d) (b : ℝ) :
    wt ω (penalty H S L b) = wt ω L - b*Rows.patch H.energy S Z := by
  rw [wt,penalty,State.mean_diff,Complex.sub_re,State.mean_smul,Rows.real_part,
    Parent.region_mean H.energy S p]
  rfl

end Direct
end Gibbs
