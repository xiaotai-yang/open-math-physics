import Gibbs.Feedback.Dual

/-! # Restricting to tests retained by an idempotent quantum channel -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open TraceDual

lemma Link.push (h : Link A B T S) (p : A.PosSemidef) (q : B.PosSemidef) : dual T A = B := by
  have r (X : Op μ) : (trace (dual T A * X)).re = (trace (B * X)).re := by
    rw [TraceDual.read,←m_mean p,h.adj,h.rev.one,m_mean q]
  apply Recovery.trace_identifies
  intro Y
  refine Complex.ext (r Y) ?_
  have i := r (Complex.I • Y)
  rwa [Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.I_mul_re,Complex.I_mul_re,neg_inj] at i

lemma UCP.mul (h : UCP T) (k : UCP S) : UCP (T*S) :=
  ⟨h.cp.mul k.cp,by rw [ContinuousLinearMap.mul_apply,k.one,h.one]⟩

lemma Link.chain (h : Link A B T S) (k : Link B C P Q) : Link A C (T*P) (Q*S) :=
  ⟨h.fwd.mul k.fwd,k.rev.mul h.rev,fun X Y => by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,h.adj,k.adj]⟩

lemma Link.id (A : Op μ) : Link A A 1 1 :=
  ⟨⟨cp_id,rfl⟩,⟨cp_id,rfl⟩,fun _ _ => rfl⟩

structure Reset (A B : Op μ) (T : Generator μ) : Prop where
  unital : UCP T
  send : dual T A = B
  stay : dual T B = B

lemma Reset.exists_link (h : Reset A B T) (p : A.PosDef) (q : B.PosDef) :
    ∃ S, Link A B T S := petz q h.unital h.send p.posSemidef

variable [Nonempty μ]

lemma Reset.price (h : Reset A B T) (p : A.PosDef) (q : B.PosDef)
    (x : T X = X) : D A B X X ≤ m B X X - m A X X := by
  have f : dual T (A+B) = B+B := by rw [map_add,h.send,h.stay]
  obtain ⟨S,s⟩ := petz (q.add q) h.unital f (p.add q).posSemidef
  have b := s.contract X
  rw [x,m_double q.posSemidef] at b
  unfold D
  linarith

lemma Link.retains (h : Link A B T S) (x : T X = X) : m A X X ≤ m B X X := by
  simpa only [x] using h.contract X

end Gibbs.Feedback
