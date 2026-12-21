import JointAreaLaws.Kernel.Push

/-! Propagation of truncation and arithmetic error across a doubling step. Only the arithmetic error pays a dimension factor in the recurrence. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B C D G H X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype G] [Fintype H] [Fintype X] [DecidableEq X] [Nonempty X]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
    [DecidableEq H] {M N : Table A B X} {u v s ε η : ℝ}

omit [Nonempty X] [DecidableEq A] [DecidableEq B] in
theorem size_step (h : size N ≤ u) (he : size (M-N) ≤ v) :
    size (join M M - join N N) ≤ v*(2*u+v) := by
  have hm : size M ≤ v+u := by
    have ht := (size_add (M-N) N).trans (add_le_add he h)
    rwa [sub_add_cancel] at ht
  have hv := (size_nn _).trans he
  have hu := (size_nn _).trans h
  rw [show join M M - join N N = join (M-N) M + join N (M-N) by
    funext a b; simp only [Pi.add_apply,Pi.sub_apply,join,Matrix.sub_mul,Matrix.mul_sub];abel]
  refine (size_add _ _).trans ((add_le_add
    ((size_join _ _).trans (mul_le_mul he hm (size_nn _) hv))
    ((size_join _ _).trans (mul_le_mul h he (size_nn _) hu))).trans_eq ?_)
  ring

structure Stage (M : Table A B X) (U : Matrix A C ℂ) (V : Matrix B D ℂ)
    (P : Table C D X) (s ε η : ℝ) : Prop where
  left : opNorm U ≤ 1
  right : opNorm V ≤ 1
  cost : 0 ≤ s
  raw : size M ≤ exp s
  large : size (push U V P - M) ≤ ε * exp s
  small : size (P - push Uᴴ Vᴴ M) ≤ η * exp s

def factor (X : Type) [Fintype X] := 4 * (Fintype.card X : ℝ)^2

theorem dim_one (X : Type) [Fintype X] [Nonempty X] : (1:ℝ) ≤ Fintype.card X := by
  exact_mod_cast (Fintype.card_pos (α := X))

omit [Nonempty X] in
theorem Stage.start [Nonempty A] [Nonempty B] (hs : 0 ≤ s) (hm : size M ≤ exp s)
    (he : size (N-M) ≤ ε) (ha : size (N-M) ≤ η) : Stage M 1 1 N s ε η := by
  refine ⟨opNorm_one.le,opNorm_one.le,hs,hm,?_,?_⟩
  · rw [push_one]
    exact he.trans (le_mul_of_one_le_right ((size_nn _).trans he) (one_le_exp hs))
  rw [conjTranspose_one,conjTranspose_one,push_one]
  exact ha.trans (le_mul_of_one_le_right ((size_nn _).trans ha) (one_le_exp hs))

namespace Stage

variable {U : Matrix A C ℂ} {V : Matrix B D ℂ} {P : Table C D X}
    (h : Stage M U V P s ε η)

include h

omit [Nonempty X] in
theorem coarse : 0 ≤ ε := nonneg_of_mul_nonneg_left ((size_nn _).trans h.large) (exp_pos _)
omit [Nonempty X] in
theorem fine : 0 ≤ η := nonneg_of_mul_nonneg_left ((size_nn _).trans h.small) (exp_pos _)

theorem local_size : size (push Uᴴ Vᴴ M) ≤ Fintype.card X * exp s := by
  have hu := h.left
  have hv := h.right
  rw [← opNorm_conjTranspose] at hu hv
  exact (size_push hu hv M).trans (mul_le_mul_of_nonneg_left h.raw (by positivity))

theorem local_error (ha : η ≤ 1) : size (join P P -
    push (U ⊗ₖ U)ᴴ (V ⊗ₖ V)ᴴ (join M M)) ≤
      (3*Fintype.card X*η)*exp (s+s) := by
  rw [conjTranspose_kronecker,conjTranspose_kronecker,double]
  refine (size_step h.local_size h.small).trans ?_
  rw [exp_add]
  have hd := dim_one X
  have hf := h.fine
  have he : 2*(Fintype.card X*exp s)+η*exp s ≤ 3*Fintype.card X*exp s := by
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans hd) (exp_pos s).le]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ η*exp s)).trans_eq (by ring)

theorem advance (he : ε ≤ 1) (ha : η ≤ 1) {L : Matrix (C × C) G ℂ} {R : Matrix (D × D) H ℂ}
    (hl : opNorm L ≤ 1) (hr : opNorm R ≤ 1) (Q : Table G H X)
    (hround : size (Q - push Lᴴ Rᴴ (join P P)) ≤ η)
    (hdrop : Fintype.card X * size (push L R Q - join P P) ≤ ε) :
    Stage (join M M) ((U ⊗ₖ U)*L) ((V ⊗ₖ V)*R) Q (s+s) (4*ε) (factor X*η) := by
  have hu := twice h.left
  have hv := twice h.right
  have hd := dim_one X
  have hf := h.fine
  have hc := h.coarse
  have hs := h.cost
  refine ⟨(opNorm_mul_le _ _).trans (mul_le_one₀ hu (opNorm_nonneg _) hl),
    (opNorm_mul_le _ _).trans (mul_le_one₀ hv (opNorm_nonneg _) hr),
    by positivity,(size_join _ _).trans (by rw [exp_add];exact mul_self_le_mul_self (size_nn _) h.raw),?_,?_⟩
  · rw [← push_push]
    apply (size_triangle _ (push (U ⊗ₖ U) (V ⊗ₖ V) (join P P)) _).trans
    rw [← push_sub,double]
    have ht := (size_push hu hv _).trans hdrop
    have hw := size_step h.raw h.large
    have hg : ε*exp s*(2*exp s+ε*exp s) ≤ 3*ε*exp (s+s) := by
      rw [exp_add]
      have hi : 2*exp s+ε*exp s ≤ 3*exp s := by
        linarith [mul_le_mul_of_nonneg_right he (exp_pos s).le]
      exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ε*exp s)).trans_eq (by ring)
    exact (add_le_add ht (hw.trans hg)).trans (by nlinarith [one_le_exp (add_nonneg hs hs)])
  rw [conjTranspose_mul,conjTranspose_mul,← push_push]
  apply (size_triangle _ (push Lᴴ Rᴴ (join P P)) _).trans
  rw [← push_sub]
  have h₁ : opNorm Lᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  have h₂ : opNorm Rᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  apply (add_le_add hround ((size_push h₁ h₂ _).trans
    (mul_le_mul_of_nonneg_left (h.local_error ha) (by positivity)))).trans
  unfold factor
  have hp := le_mul_of_one_le_right hf (one_le_exp (add_nonneg hs hs))
  have hh := le_mul_of_one_le_left (mul_nonneg hf (exp_pos (s+s)).le) (one_le_pow₀ (n := 2) hd)
  linarith

end Stage


end JointAreaLaws.Kernel
