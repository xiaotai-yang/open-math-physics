import Magnets.Hull.Patches

/-! # Factorization for tensor products of two real words -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

namespace Source

lemma plain (b : Source δ a s ρ) (g : Local s δ S G) : (ρ.mean G).im = 0 :=
  (b.real.mul g.real).imag

lemma pos (b : Source δ a s ρ) (g : Local s δ S G) : 0 < (ρ.mean G).re := by
  obtain ⟨_,_,p⟩ := g
  exact b.positive p

lemma apart (b : Source δ a s ρ) (g : Local s δ S G) (h : Local s δ T H)
    (d : Apart n S T) :
    (ρ.mean (G*H)).re ≤ (ρ.mean G).re * (ρ.mean H).re * exp (T.card*exp (-a*n)) := by
  obtain ⟨U,l,p⟩ := g
  obtain ⟨V,m,q⟩ := h
  apply (b.pair p q (apart_sub d l m)).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card m)) (exp_pos _).le))
      (mul_pos (b.positive p) (b.positive q)).le

lemma prod (b : Source δ a s ρ) (g : Local s δ S G) (H : Op (Bits Λ)) :
    ((ρ.prod ρ).mean (G ⊗ₖ H)).re = (ρ.mean G).re * (ρ.mean H).re := by
  rw [State.prod_mean,Complex.mul_re,b.plain g,zero_mul,sub_zero]

lemma two_pos (b : Source δ a s ρ) (p : Two s δ S X) : 0 < ((ρ.prod ρ).mean X).re := by
  obtain ⟨G,H,g,h,rfl⟩ := p
  rw [b.prod g]
  exact mul_pos (b.pos g) (b.pos h)

lemma two_pair (b : Source δ a s ρ) (p : Two s δ S X) (q : Two s δ T Y) (d : Apart n S T) :
    ((ρ.prod ρ).mean (X*Y)).re ≤ ((ρ.prod ρ).mean X).re * ((ρ.prod ρ).mean Y).re *
      exp (2*T.card*exp (-a*n)) := by
  obtain ⟨G,H,g,h,rfl⟩ := p
  obtain ⟨P,Q,u,v,rfl⟩ := q
  have z := Rotation.away_disjoint d
  rw [← mul_kronecker_mul,b.prod (g.mul u z),b.prod g,b.prod u]
  apply (mul_le_mul (b.apart g u d) (b.apart h v d) (b.pos (h.mul v z)).le
    ((b.pos (g.mul u z)).le.trans (b.apart g u d))).trans_eq
  rw [mul_assoc (2:ℝ),two_mul,exp_add]
  ring

end Source
end Magnets.Lee.Flow
