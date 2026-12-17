import Magnets.Ward.Mean

/-! # Collecting the shifts of a large packet about one smaller packet -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

variable (W : Band h n t K)

def Band.gain (X : Stream Λ) (a b c : Axis) (g : Profile) (x : Site 2) :=
  ∑ i ∈ W.all, (W.weight:ℂ) • offsetTerm X a b c (W.field i) g x

lemma Band.gain_eq (X : Stream Λ) (a b c : Axis) (g : Profile) (x : Site 2) :
    W.gain X a b c g x =
      L X a c g (X b (star (W.col x))) -
      L X c b g (X a (W.col x)) - L X a b g (X c (W.col x)) := by
  have p : star (W.col x) = ∑ i ∈ W.all, ((W.weight:ℂ)*W.field i x) • star (W.field i) := by
    rw [col,column,star_sum]
    refine sum_congr rfl fun i _ => ?_
    funext y
    simp only [Pi.star_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def,map_mul,
      Complex.conj_ofReal,starRingEnd_self_apply]
  rw [p]
  simp only [gain,offsetTerm,col,column,map_sum,map_smul,L_sum,L_smul,
    smul_sub,sum_sub_distrib,smul_smul]

lemma Band.gain_sub (X : Stream Λ) (a b c : Axis) (g : Profile) (x : Site 2)
    (p : star h = h) :
    W.gain X a b c g x - mixed X a b c g h =
      L X a c g (X b (star (W.col x+Complex.I • h))) -
      L X c b g (X a (W.col x+Complex.I • h)) -
      L X a b g (X c (W.col x+Complex.I • h)) := by
  have y : star (Complex.I • h) = (-Complex.I) • h := by
    have d : star (Complex.I • h) = (-Complex.I) • star h := by funext i; simp
    rw [d,p]
  rw [W.gain_eq,mixed,star_add,y]
  simp only [map_add,map_smul,L_add,L_smul]
  module

lemma Band.gain_bound (E : Expansion X r K) (p : ProfileAt h n K) (l : r ≤ s)
    (e : Frame a b c 1) (q : Packet x s K g) :
    ‖W.gain X a b c g x - mixed X a b c g h‖ ≤
      3*(localFactor K K * s * tolerance K n t (3*s)) := by
  have y := W.approx x (3*s)
  have u := W.tol p.large (3*s)
  rw [W.gain_sub _ _ _ _ _ _ p.real]
  have y₁ := E.window p.large e.flip.cycle q y.starred u l
  have y₂ := E.window p.large e.cycle.flip q y u l
  have y₃ := E.window p.large e q y u l
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add y₁ y₂)) y₃).trans_eq (by ring))

end Magnets.Ward
