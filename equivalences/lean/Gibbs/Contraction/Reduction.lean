import Gibbs.Contraction.Score

/-!
# The contraction estimate in terms of three half distances

Only two absolute conditioning errors enter, independently of the
dimension of the shell and of the probabilities of the effects.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

lemma combine_errors {d x y p b c : ℂ} {a e l w : ℝ}
    (h : ‖d - (x-y)‖ ≤ a) (u : ‖x-p*b‖ ≤ e) (v : ‖y-p*c‖ ≤ e)
    (k : ‖(b-c)/2‖ ≤ l) (t : ‖p+p‖ ≤ w) : ‖d‖ ≤ l*w+a+2*e := by
  have r : ‖p*b-p*c‖ ≤ l*w := by
    rw [show p*b-p*c = (b-c)/2 * (p+p) by ring,norm_mul]
    exact mul_le_mul k t (norm_nonneg _) ((norm_nonneg _).trans k)
  have q := (norm_sub_le (x-p*b) (y-p*c)).trans (add_le_add u v)
  have f := (norm_add_le ((x-p*b)-(y-p*c)) (p*b-p*c)).trans (add_le_add q r)
  rw [show x-p*b-(y-p*c)+(p*b-p*c) = x-y by ring] at f
  have i := (norm_add_le (d-(x-y)) (x-y)).trans (add_le_add h f)
  rw [sub_add_cancel] at i
  linarith

variable {H : Sample d} {B C : Exterior H.sites S}
  {i : I ⊆ H.sites} {t : T ⊆ H.sites} {δ a b l w : ℝ}

def CloseOn (H : Sample d) (B C : Exterior H.sites S) (i : I ⊆ H.sites) (δ : ℝ) :=
  ∀ X : Op (Bits I), X.IsHermitian → ‖X‖ ≤ 1 → ‖Difference H B C (localOp i X)‖ ≤ δ

def Diameter (H : Sample d) (i : I ⊆ H.sites) (U : Region d) (δ : ℝ) :=
  ∀ B C : Exterior H.sites U, CloseOn H B C i δ

def Post (H : Sample d) (i : I ⊆ H.sites) (S U : Region d)
    (t : T ⊆ H.sites) (δ : ℝ) :=
  ∀ (E : Exterior H.sites S) (P : Op (Bits T)), Effect P →
    ∃ B : Exterior H.sites U, ∀ X : Op (Bits I),
      ‖E.value H.energy (localOp i X * localOp t P) -
        E.value H.energy (localOp t P) * B.value H.energy (localOp i X)‖ ≤ δ * ‖X‖

lemma prediction.apply (p : prediction H B C t a) (m : Post H i S U t b)
    (h : Diameter H i U l) (z : CloseOn H B C t w)
    (s : I ⊆ S) (k : Disjoint I T) (e : 0 ≤ b) : CloseOn H B C i (l*w+a+2*b) := by
  obtain ⟨E,P,N,L,u,v,y,g,f,j,q⟩ := p
  obtain ⟨B',x⟩ := m E P u
  obtain ⟨C',x'⟩ := m E N v
  intro X a r
  have d := q i s k X a r
  have c : E.value H.energy (localOp i X * localOp t (P-N)) =
      E.value H.energy (localOp i X * localOp t P) -
      E.value H.energy (localOp i X * localOp t N) := by
    rw [map_sub,Matrix.mul_sub]
    exact map_sub (((E.energy H.energy).gibbs.meanMap).comp
      (embedding (leftOp H.Space (Bath E.m)))) _ _
  rw [c] at d
  have o := mul_le_of_le_one_right e r
  have t' := x' X
  rw [← f] at t'
  have s' := z L y g
  rw [← j,← f] at s'
  exact combine_errors d ((x X).trans o) (t'.trans o) (h B' C' X a r) s'

end Contraction
end Gibbs
