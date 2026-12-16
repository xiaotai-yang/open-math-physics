import Gibbs.Feedback.Bounded

/-! # Two positive weights define two strictly contractive branches -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
structure Merge (A B : Op μ) (L M : Generator μ) : Prop where
  left : CP L
  right : CP M
  sum : L 1 + M 1 = 1
  small : ‖L‖ < 1
  other : ‖M‖ < 1
  l : ∀ X Y, m (A+B) X (L Y) = m A X Y
  r : ∀ X Y, m (A+B) X (M Y) = m B X Y

lemma small [Nonempty μ] (e : Vᴴ*V + Wᴴ*W = 1) (w : IsUnit W) :
    ‖sandwich V‖ < 1 := by
  apply (single V).norm.trans_lt
  rw [sandwich_apply,mul_one]
  apply strict (posSemidef_conjTranspose_mul_self _)
  rw [← eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)]
  exact branch w

theorem merge [Nonempty μ] (p : A.PosDef) (q : B.PosDef) : ∃ L M, Merge A B L M := by
  have d := p.add q
  obtain ⟨V,v,u⟩ := factor p d
  obtain ⟨W,w,t⟩ := factor q d
  have e : Vᴴ * V + Wᴴ * W = 1 := by
    have e₁ := congrArg (fun X => Xᴴ * X) v
    have e₂ := congrArg (fun X => Xᴴ * X) w
    simp only [conjTranspose_mul,root_star,square p.posSemidef,square q.posSemidef] at e₁ e₂
    apply (invertible d).mul_right_cancel
    apply (invertible d).mul_left_cancel
    rw [Matrix.add_mul,Matrix.mul_add,one_mul,square d.posSemidef]
    simp only [Matrix.mul_assoc] at e₁ e₂ ⊢
    rw [e₁,e₂]
  refine ⟨_,_,single V,single W,?_,small e t,small ((add_comm _ _).trans e) u,
    m_map v,m_map w⟩
  simpa only [sandwich_apply,mul_one] using e

theorem Merge.ucp (h : Merge A B L M) : UCP (L+M) :=
  ⟨h.left.add h.right,h.sum⟩

lemma Merge.mix (h : Merge A B L M) (X Y Z : Op μ) :
    m (A+B) X (L Y + M Z) = m A X Y + m B X Z := by
  rw [m_add,h.l,h.r]

lemma Merge.join (h : Merge A B L M) (X Y : Op μ) :
    m (A+B) X ((L+M) Y) = m A X Y + m B X Y := h.mix _ _ _

theorem superadd [Nonempty μ] (p : A.PosDef) (q : B.PosDef) (X : Op μ) :
    m A X X + m B X X ≤ m (A+B) X X := by
  obtain ⟨L,M,h⟩ := merge p q
  rw [← h.join]
  refine bounded (L+M) h.ucp.bound (A+B) ?_ X
  intro Y
  rw [h.join,h.join Y,h.join]
  linarith [polarization A ((L+M) Y) Y,polarization B ((L+M) Y) Y]

end Gibbs.Feedback
