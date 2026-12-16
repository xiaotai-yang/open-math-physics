import Gibbs.Shell.Deviation

/-! # Control all local tests by one comparison Hamiltonian -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty μ]

lemma local_run (g : K.IsHermitian) (f : Op κ →⋆ₐ[ℂ] Op μ) (x : A.IsHermitian)
    (z : ∃ Y, f Y = A) (P : Op κ) (p : P.IsHermitian)
    (l : ∀ n : ℕ, let B := run g T A n
      ‖ham T K B - ham T (f P) B‖ ≤ 2^n * ε) (n : ℕ) :
    Detector.Approx f (run g T A n) (2^n * (2*ε)) := by
  obtain ⟨Y,rfl⟩ := z
  refine ⟨run p T Y n, selfadjoint p T (hermitian_of f x) n,?_⟩
  rw [norm_sub_rev]
  exact deviation g p l n

omit [Nonempty μ] in
lemma combine_error (t : 0 ≤ T) (y : ‖B‖ ≤ 2)
    (w : ‖ham T K B - ham T H B‖ ≤ 2^n * b)
    (z : ‖A-H‖ ≤ a) :
    ‖ham T K B - ham T A B‖ ≤ 2^n * (b+4*T*a) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ham T H B) _).trans
  rw [mul_add]
  apply add_le_add w
  apply (ham_error t _ _ _ y).trans
  have u := (norm_nonneg _).trans z
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 4*T)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))

end Gibbs.Shell
