import Magnets.Device.Embed

/-! # Joint vacuum and excitation energy of disjoint devices -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}


omit [DecidableEq μ] in
lemma proj_product (p : Projection P) (q : Projection X) (u : Commute P X) :
    Projection (P*X) := by
  refine ⟨?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,p.herm.eq,q.herm.eq,u.eq]
  rw [←Matrix.mul_assoc,Matrix.mul_assoc P X,←u.eq,←Matrix.mul_assoc,p.sq,Matrix.mul_assoc,q.sq]

lemma Gap.pair (p : Gap H P a) (q : Gap G X a) (u : Commute P X) :
    Gap (H+G) (P*X) a := by
  refine ⟨p.nn.add q.nn,proj_product p.proj q.proj u,p.cost,?_⟩
  have h : Commute (1-P) (1-X) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right u)
  have s := (proj_product p.proj.other q.proj.other h).pos
  rw [show H + G - (↑(a^2):ℂ) • (1-P*X) =
    (H - (↑(a^2):ℂ) • (1-P)) + (G - (↑(a^2):ℂ) • (1-X)) +
    (↑(a^2):ℂ) • ((1-P)*(1-X)) by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
      simp only [smul_sub];abel]
  exact (p.bound.add q.bound).add (s.smul (by exact_mod_cast sq_nonneg a))

lemma Gap.vacant (p : 0 < a) : Gap (0:Op μ) 1 a :=
  ⟨PosSemidef.zero,⟨isHermitian_one,one_mul _⟩,p,by simp;exact PosSemidef.zero⟩

lemma Gap.enlarge (p : Gap H P a) (g : (G-H).PosSemidef) : Gap G P a := by
  have h := g.add p.nn
  have i := g.add p.bound
  rw [sub_add_cancel] at h
  rw [←add_sub_assoc,sub_add_cancel] at i
  exact ⟨h,p.proj,p.cost,i⟩

omit [DecidableEq μ] in
lemma double_zero {X P A : Op μ} (p : P*X=X) (h : X.IsHermitian) (u : P.IsHermitian)
    (e : P*A*P = 0) : X*A*X = 0 := by
  have q := congrArg Matrix.conjTranspose p
  rw [conjTranspose_mul,h.eq,u.eq] at q
  calc
    _ = X*(P*A*P)*X := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,q,Matrix.mul_assoc _ P,p]
    _ = 0 := by rw [e,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq μ] in
lemma under_eq {P T A B : Op μ} (p : P*T=T) (s : T.IsHermitian) (t : P.IsHermitian)
    (e : P*A*P = P*B*P) : T*A*T = T*B*T := by
  have g : P*(A-B)*P = 0 := by rw [Matrix.mul_sub,Matrix.sub_mul,e,sub_self]
  have i := double_zero p s t g
  rwa [Matrix.mul_sub,Matrix.sub_mul,sub_eq_zero] at i

end Chiral
end Magnets
