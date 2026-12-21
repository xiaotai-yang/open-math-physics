import JointAreaLaws.Numeric.Accuracy
import JointAreaLaws.Port.Correlations

/-! Evaluation of a general four-layer correlator by normalized Gaussian integer products. The error is relative to the partition scale even when the trace vanishes. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port Loop
variable {I J K X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    {p : Perm I} {T : Operator I J X} {m n q h : ℕ} {u C M κ δ : ℝ}

def files (T : Operator I J X) (i : I) (h : ∀ j,‖T.weights i j‖ ≤ 1) : Source J :=
  ⟨T.weights i,Loop.transfer (T.terms i),h⟩

omit [Fintype I] [DecidableEq I] [DecidableEq X] [Nonempty X] in
theorem file_eq (i : I) (h : ∀ j,‖T.weights i j‖ ≤ 1) :
    (files T i h).matrix = Loop.transfer (gate T.weights T.terms i) := by
  ext j k;rw [files,Source.matrix,diagonal_mul]
  simp only [gate,Loop.transfer,of_apply,trace_smul,smul_eq_mul]

theorem file_leaf (ht : T.Limit p 1 C M u) (i : I) (D : Matrix J J Digit)
    (hu : Fintype.card X * u ≤ 2^h)
    (hv : 1 ≤ (2:ℝ)^h * ‖trace (T.idleEntry i)‖)
    (he : ∀ j k, ‖((Fixed D (3*h)).value - Loop.transfer (gate T.weights T.terms i)) j k‖ ≤
      4/2^(3*h)) :
    Estimate (files T i (ht.weights i)) h D := by
  refine ⟨?_,⟨T.idle,T.idle,hv⟩,by rwa [file_eq]⟩
  intro j k
  rw [file_eq,Loop.transfer,of_apply,gate,trace_smul,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ht.weights _ _)).trans
    ((trace_norm _).trans ((mul_le_mul_of_nonneg_left (ht.entries _ _ _)
      (by positivity)).trans hu))

theorem file_error (hm : 0 < m) {T : Operator (Fin m) J X}
    (ht : T.Limit (finRotate m) 1 C M u) (hc : 1 ≤ C) (hz : 0 ≤ M)
    {Q : Block J} (hQ : Tree n q (List.ofFn fun i => files T i (ht.weights i)) Q)
    (hn : 0 < n) (hd : Tree.growth J C n m ≤ δ) (hd' : δ ≤ 1/2) :
    ‖trace Q.value - trace (T.value (finRotate m))‖ ≤ 2*δ*M := by
  letI : Nonempty J := ⟨T.idle⟩
  have hv := Tree.linear hm _ hQ hn hc hz ht.physical.trace hd hd'
  simp only [file_eq] at hv
  rw [Operator.value,evaluate_trace,trace_eq hm]
  exact hv

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem pivot {P : Operator I K X} (ht : ∀ i,Inverse (T.idleEntry i) κ)
    (hp : ∀ i,Inverse (P.idleEntry i) κ) (V W V' W' : I → Op X)
    (hκ : κ^4 ≤ 2^h) (i : I) :
    1 ≤ (2:ℝ)^h * ‖trace (((T.side V W).pair (P.side V' W')).idleEntry i)‖ :=
  (Operator.side_pivot ht hp V W V' W' i).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))


end JointAreaLaws.Numeric
