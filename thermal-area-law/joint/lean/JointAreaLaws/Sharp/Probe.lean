import JointAreaLaws.Sharp.Errors
import JointAreaLaws.Lower.Cut

/-! Logarithm-free one-cut estimates for bounded time ratios. A site of the chain includes the physical and purifying indices together. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Short.osr_le {X : Op (ι × κ)} {r : ℕ} (h : Short X r) : osr X ≤ r := by
  obtain ⟨I,i,L,R,hr,rfl⟩ := h
  let A : Matrix (κ × κ) I ℂ := Matrix.of fun p j => star (R j p.1 p.2)
  let B : Matrix I (ι × ι) ℂ := Matrix.of fun j q => star (L j q.1 q.2)
  have he : flatten (∑ j,L j ⊗ₖ R j) = A * B := by
    ext p q
    simp [flatten,Matrix.sum_apply,Matrix.mul_apply,kroneckerMap_apply,A,B,mul_comm]
  rw [osr,he]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans hr)

namespace Sharp
variable {d D R k u : ℕ} {Λ : Box D d} {A : Λ.Region} {b c s x : ℝ}

theorem probe_short {P : Op Λ.Config} (hP : Λ.Probe k P) (A : Λ.Region) :
    Short (Λ.across A P) (d^(2*k)) := by
  obtain ⟨_,Z,hz,hs⟩ := hP
  obtain ⟨L,_,he⟩ := Box.supported_expansion hs
  refine ⟨Λ.Basis Z × Λ.Basis Z,inferInstance,
    fun i => L i.1 i.2 • Box.selector i.1 i.2 A,
    fun i => Box.selector i.1 i.2 Aᶜ,?_,?_⟩
  · have hh := (Λ.basis_card Z).trans (Nat.pow_le_pow_right Λ.size_pos hz)
    rw [Fintype.card_prod,two_mul,pow_add]
    exact Nat.mul_le_mul hh hh
  rw [he]
  simp only [smul_kronecker,← Box.unit_cut]
  ext i j;simp [Box.across,Matrix.sum_apply]

theorem quarter_bound (σ : State Λ.Config) (A : Λ.Region) {z : ℂ} (hz : z.re = 1/4) :
    sx (1/4) (Λ.across A (cp σ z)) ≤ 1 := by
  rw [Box.across,sx_relabel,← hz]
  exact (unitBall_iff _ _).mp (cp_ball _ (by linarith))

theorem two_sides (H : Λ.Local R b) (ha : Λ.boundary A ≤ 1)
    (hr : 1 ≤ R) (hb : 0 < b) (hs : |s| ≤ c) (hx : 0 ≤ x)
    (hu : width ((1+c^2)*b) x ≤ u)
    {P : Op Λ.Config} (hp : Λ.Probe k P) :
    ∃ M : Op (Λ.Basis A × Λ.Basis Aᶜ),
      (osr M:ℝ) ≤ exp (46 * base D d R * u) * d^(2*k) ∧
      matHsNorm (Λ.across A (H.probeWord s P)-M) ≤ 3*exp (-x) := by
  have hh {z : ℂ} (hz : z.re = 1/4) (ht : |z.im| = |s|) :
      ∃ L : Op (Λ.Basis A × Λ.Basis Aᶜ),∃ n : ℕ,
        (n:ℝ) ≤ exp (23 * base D d R * u) ∧ Short L n ∧
        sx (1/4) (Λ.across A (cp H.σ z)-L) ≤ exp (-x) := by
    have he : b*‖z‖^2 ≤ (1+c^2)*b := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hz,← sq z.im,← sq_abs z.im,ht]
      rw [mul_comm (1+c^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s]) hb.le
    obtain ⟨j,hj⟩ := choose_depth hb hx (by nlinarith [mul_nonneg (sq_nonneg c) hb.le]) he hu
    obtain ⟨n,hn,L,hL,hc⟩ := sparse_cut H ha hr hb hz hj
    rw [show (4:ℝ)=1/(1/4) by norm_num] at hc
    exact ⟨L,n,hn,hL,hc.sx_le (by norm_num) (by norm_num)⟩
  let z := (1/4:ℂ)-s*Complex.I
  let w := (s:ℂ)*Complex.I+1/4
  obtain ⟨L,n,hn,hL,hxL⟩ := hh (z := z) (by simp [z]) (by simp [z])
  obtain ⟨G,m,hm,hG,hxG⟩ := hh (z := w) (by simp [w]) (by simp [w])
  refine ⟨L*Λ.across A P*G,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (((hL.mul (probe_short hp A)).mul hG).osr_le))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_right_comm]
    conv_rhs => rw [show 46*base D d R*u = 23*base D d R*u + 23*base D d R*u by ring,exp_add]
    gcongr
  rw [H.split_probe]
  have hM : ‖Λ.across A P‖ ≤ 1 := by
    have hf := sx_relabel 0 P (Λ.split A)
    rw [sx_zero,sx_zero] at hf
    exact hf.trans_le hp.1
  have he (U V : Op Λ.Config) : Λ.across A (U*V) = Λ.across A U * Λ.across A V :=
    (submatrix_mul_equiv _ _ _ _ _).symm
  rw [he,he]
  exact quarter_error (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (quarter_bound H.σ _ (z := z) (by simp [z])) (quarter_bound H.σ _ (z := w) (by simp [w]))
    hM hxL hxG

end Sharp

end JointAreaLaws
