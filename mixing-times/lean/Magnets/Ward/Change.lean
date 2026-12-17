import Magnets.Ward.Shift

/-! # The mixed expectation after the subtraction -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}


lemma shift_error {q A B C D E F G : ℂ} (_i : 0 ≤ δ) (j : 0 ≤ M) (v : ‖q‖ ≤ M)
    (a : ‖A-B‖ ≤ 4*δ*M^2) (b : ‖C-D‖ ≤ 4*δ*M^2)
    (c : ‖E-F‖ ≤ 4*δ*M^2) (k : ‖G‖ ≤ 2*δ*M) :
    ‖q*(A-B)-conj q*(C-D)-conj q*(E-F)-conj q*q*G‖ ≤ 14*δ*M^3 := by
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [norm_mul,RCLike.norm_conj]
  calc
    _ ≤ M*(4*δ*M^2)+M*(4*δ*M^2)+M*(4*δ*M^2)+M*M*(2*δ*M) := by gcongr
    _ = _ := by ring

lemma Pairing.shift (q : Pairing X m δ M g) (r : Pairing X m δ M f)
    (d : IsCurrent X) (e : Frame a b c 1) (i : 0 ≤ δ) (j : 0 ≤ M) (k : ‖f x‖ ≤ M) :
    ‖m (L X a b f (Z X a b g)) - m (L X a b (offset f x) (Z X a b g)) -
      m (offsetTerm X a b c f g x)‖ ≤ 14*δ*M^3 := by
  have v := shift_error i j k (q.move r.reverse i a c b) (q.move r.direct i c b a)
    (q.move r.direct i a b c)
    (show ‖m (Z X a a g) - m (Z X c c g)‖ ≤ 2*δ*M by
      exact (norm_sub_le _ _).trans
        ((add_le_add (q.cancel i _ _) (q.cancel i _ _)).trans_eq (by ring)))
  rw [shift_score d e x,offsetTerm]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  exact le_trans (le_of_eq (congrArg Norm.norm (by ring))) v

set_option maxHeartbeats 60000 in
lemma Pairing.cross (q : Pairing X m δ M g) (r : Pairing X m δ M f)
    (d : IsCurrent X) (e : Frame a b c 1) (p : Controlled m u δ) (b₀ : RealTest m)
    (i : 0 ≤ δ) (j : 1 ≤ M) (o : 0 ≤ u) (k : ‖f x‖ ≤ M)
    (v : Size M (src X a (offset f x))) (w : Size M (src X b (Star.star (offset f x))))
    (l : Mild (src X a (offset f x)) (src X b (Star.star (offset f x)))
      (src X a g) (src X b (Star.star g)) K) :
    (m (Z X a b f ◇ₘ Z X a b g)).re ≤ (m (offsetTerm X a b c f g x)).re +
      23*δ*M^4 + 10*u*K^2 := by
  have n := zero_le_one.trans j
  have z := (q.direct a).2.score (q.reverse b).2
  change ‖Z X a b g‖ ≤ _ at z
  have h := (real_budget _).trans ((r.wick i a b (Z X a b g)).trans
    (mul_le_mul_of_nonneg_left z (by positivity)))
  have y := (real_budget _).trans (q.shift r d e i n k)
  have h' := l.control p b₀ o i (q.direct a).1 (q.reverse b).1 (q.direct a).2 (q.reverse b).2
    v w j
  change (m (L X a b (offset f x) (Z X a b g))).re ≤ _ at h'
  simp only [Complex.sub_re] at h y
  linarith only [h,h',y,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j (by decide : 3 ≤ 4)) i]

end Magnets.Ward
