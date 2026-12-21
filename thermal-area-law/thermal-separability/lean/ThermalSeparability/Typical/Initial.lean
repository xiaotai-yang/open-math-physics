import ThermalSeparability.Typical.LocalImage

/-! Put the first two typical projections in their natural order.
The first controls the column Gram matrix, the second controls the
compressed marginal. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable {a b c d δ ε : ℝ}

theorem col_window {σ : State (A × B)} {τ : State B} {F : Op (A × B)} {G : Op B}
    (hf : Window σ a b δ F) (hg : Window τ c d δ G) (e : (right σ).mat = τ.mat) :
    matPtrace1 F ≤ (exp b:ℂ) • τ.mat ∧
    G * matPtrace1 F * G ≤ (exp (b-c):ℂ) • 1 := by
  have bound : matPtrace1 F ≤ (exp b:ℂ) • τ.mat := by
    rw [←e,right_mat,←matPtrace1_smul,Matrix.le_iff,←ptr_sub]
    exact posSemidef_matPtrace1 (Matrix.le_iff.mp hf.covered)
  have he := sandwich_mono bound G
  rw [hg.proj.herm.eq,Matrix.mul_smul,Matrix.smul_mul] at he
  refine ⟨bound,he.trans ((scale_mono hg.upper (exp_pos b).le).trans_eq ?_)⟩
  rw [smul_smul,sub_eq_add_neg,exp_add,Complex.ofReal_mul]

theorem right_error {ρ : State A} {M E : Op A} {s : ℝ} (h : Projection E)
    (he : (ρ.mean (1-E)).re ≤ ε^2) (hp : 0 ≤ ε)
    (hk : matHsNorm (ρ.eval sqrt - ρ.eval sqrt*M) ≤ s) :
    matHsNorm (ρ.eval sqrt - ρ.eval sqrt*(M*E)) ≤ s+ε := by
  have g : matHsNorm (ρ.eval sqrt - ρ.eval sqrt*E) ≤ ε := by
    rw [←show ρ.eval sqrt*(1-E) = ρ.eval sqrt - ρ.eval sqrt*E by rw [Matrix.mul_sub,mul_one]]
    exact le_of_sq_le_sq ((h.compl.test ρ).trans_le he) hp
  rw [←Matrix.mul_assoc]
  apply (hs_triangle _ (ρ.eval sqrt*E) _).trans
  rw [←Matrix.sub_mul,add_comm s]
  exact add_le_add g ((right_contract h.contract).trans hk)

omit [DecidableEq A] in
theorem column_gram {U : Matrix A B ℂ} {G : Op B} (hg : Projection G) :
    gram (U*G) ≤ gram U := by
  have h := (Matrix.le_iff.mp hg.le_one).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h
  rw [gram,gram,conjTranspose_mul,hg.herm.eq,←Matrix.mul_assoc,Matrix.mul_assoc U G G,hg.sq]
  exact Matrix.le_iff.mpr h

variable [Nonempty A] {P : Powers.Site B} {ρ : State (A × B)}

theorem first {F : Op (P.add A).L} {G : Op P.L}
    (hf : Window ((P.add A).red ρ) a b (ε^2) F) (hg : Window (P.red (right ρ)) c d (ε^2) G)
    (hp : 0 ≤ ε) :
    ∃ M : Op (A × B), (P.add A).Contains M ∧
      gram (fold M) ≤ (exp (b-c):ℂ) • 1 ∧
      matHsNorm (ρ.eval sqrt - ρ.eval sqrt*M) ≤ 2*ε := by
  let D := (P.add A).inc F
  let E := sndOp A B (P.inc G)
  have hd := hf.proj.lift (P.add A).inc
  have hg' := hg.proj.lift P.inc
  have he := hg'.lift (sndOp A B)
  refine ⟨D*E, (Powers.Site.Contains.mul ⟨_,rfl⟩ ⟨_,P.add_snd _⟩),?_,?_⟩
  · apply reverse_gram (exp_pos _)
    unfold E
    rw [fold_right,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (fold D)ᴴ,
      fold_col,hg'.herm.eq]
    have hD : Dᴴ*D = D := by unfold D;rw [hd.herm.eq,hd.sq]
    rw [hD]
    have hcol := (col_window (σ:= (P.add A).red ρ) hf hg (P.add_red ρ)).2
    unfold D
    erw [ptr_local,←Matrix.mul_assoc (P.inc G),←map_mul,←map_mul]
    exact (inc_mono P hcol).trans_eq (by rw [map_smul,map_one])
  · have h0 : matHsNorm (ρ.eval sqrt - ρ.eval sqrt*D) ≤ ε := by
      rw [←show ρ.eval sqrt*(1-D) = ρ.eval sqrt - ρ.eval sqrt*D by rw [Matrix.mul_sub,mul_one]]
      apply le_of_sq_le_sq _ hp
      rw [hd.compl.test]
      rw [←map_one (P.add A).inc,←map_sub,Site.mean]
      exact hf.small
    rw [two_mul]
    apply right_error he _ hp h0
    rw [← map_one (sndOp A B),←map_sub,mean_snd,←map_one P.inc,←map_sub,Site.mean]
    exact hg.small

end ThermalSeparability.Typical
