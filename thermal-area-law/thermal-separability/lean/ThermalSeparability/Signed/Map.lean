import ThermalSeparability.Signed.Link
import Gibbs.Quantum.Numerical

/-! A signed Choi matrix with two normalized positive majorants takes
PPT measurement error to ordinary trace error, with constant one. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def SubChoi (T : Op (B × C)) : Prop :=
  T.IsHermitian ∧ ∃ S : Op (B × C), Covers S T ∧ matPtrace2 S ≤ 1

def Signed (T : Op (B × C)) : Prop := SubChoi T ∧ SubChoi (ptRight T)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem ptRight_herm {X : Op (A × B)} (h : X.IsHermitian) : (ptRight X).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  exact congrArg (fun P => P (i,l) (k,j)) h.eq

theorem SubChoi.bound {T : Op (B × C)} (hT : SubChoi T) {X : Op (A × B)}
    (hx : X.PosSemidef) : trNorm (link X T) ≤ X.trace.re := by
  obtain ⟨_,S,hc,hs⟩ := hT
  exact link_first_bound hc hs hx

theorem SubChoi.pull_norm {T : Op (B × C)} (hT : SubChoi T)
    {M : Op (A × C)} (hh : M.IsHermitian) (hm : ‖M‖ ≤ 1) : ‖pull T M‖ ≤ 1 := by
  apply Gibbs.norm_of_hermitian_tests (pull_hermitian hT.1 hh) zero_le_one
  intro ρ
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  by_cases hc : Nonempty C
  · rw [State.mean,trace_mul_comm,pull_eq]
    exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
      ((mul_le_of_le_one_left (trNorm_nonneg _) hm).trans
        ((hT.bound ρ.psd).trans_eq (by simp)))
  · have he : IsEmpty C := not_nonempty_iff.mp hc
    rw [State.mean,trace_mul_comm,pull_eq]
    simp [trace]

theorem Signed.adjoint {T : Op (B × C)} (hT : Signed T)
    {M : Op (A × C)} (hh : M.IsHermitian) (hm : ‖M‖ ≤ 1) :
    Admissible (pull T M) := by
  refine ⟨pull_hermitian hT.1.1 hh,hT.1.pull_norm hh hm,?_⟩
  rw [pull_pt]
  exact hT.2.pull_norm hh.transpose ((op_transpose M).trans_le hm)

theorem Signed.transfer [Nonempty A] [Nonempty C] {T : Op (B × C)} (hT : Signed T)
    {X Y : Op (A × B)} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    {δ : ℝ} (h : PPTClose X Y δ) :
    trNorm (link X T - link Y T) ≤ δ := by
  rw [← link_left_sub]
  obtain ⟨M,hh,hm,he⟩ := trace_witness (link_hermitian (hx.sub hy) hT.1.1)
  have hp := h _ (hT.adjoint hh hm)
  rw [pull_eq] at hp
  exact he.symm.trans_le hp

theorem link_contract [Nonempty A] [Nonempty C] {T : Op (B × C)} (hT : SubChoi T)
    {X Y : Op (A × B)} (hx : X.IsHermitian) (hy : Y.IsHermitian) [Nonempty B] :
    trNorm (link X T - link Y T) ≤ trNorm (X-Y) := by
  rw [←link_left_sub]
  obtain ⟨M,hh,hm,he⟩ := trace_witness (link_hermitian (hx.sub hy) hT.1)
  rw [←he]
  have h := (abs_le.mp (tr_pair_le (X-Y) (hT.pull_norm hh hm))).2
  change (trace (M * link (X-Y) T)).re ≤ _
  change (trace (pull T M * (X-Y))).re ≤ trNorm (X-Y) at h
  rwa [pull_eq] at h

omit [Fintype B] [DecidableEq C] in
theorem channels_sub {T : Op (B × C)} (hp : T.PosSemidef) (ht : matPtrace2 T = 1) :
    SubChoi T :=
  ⟨hp.1,T,⟨le_rfl,neg_le_self hp.nonneg⟩,ht.le⟩

end ThermalSeparability
