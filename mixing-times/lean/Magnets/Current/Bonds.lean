import Magnets.Current.Identity
import Magnets.Current.Exchange
import Magnets.Current.Embed

/-!
# The physical current is a sum of filtered bond currents

There is no positivity restriction on the signs of the exchange constants.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}

structure Isotropic (D : Energy (Bits Λ)) (R : ℕ) (J : ℝ)
    (E : Finset (Edge 2)) (j : Edge 2 → ℝ) : Prop where
  nonneg : 0 ≤ J
  inside : Internal Λ E
  short : Short R E
  bound : ∀ e ∈ E, |j e| ≤ J
  total_eq : D.mat = total Λ (exchange E (uniformBond j))

def flux (j : Edge 2 → ℝ) (e : Edge 2) (a : Axis) :=
  (2:ℂ) • (onsite (ends e) (rsite e,a) ◃ₘ bondOp j e)

lemma flux_norm (v : |j e| ≤ J) (a : Axis) : ‖flux j e a‖ ≤ 6*J := by
  have p : ‖bondOp j e‖ ≤ 3*J := pair_bound (fun _ => v)
  have h := norm_turn (onsite (ends e) (rsite e,a)) (bondOp j e)
  rw [onsite_norm,one_mul] at h
  rw [flux,norm_smul,Complex.norm_ofNat]
  linarith only [p,h]

lemma flux_vector (j : Edge 2 → ℝ) (e : Edge 2) : SpinVector (flux j e) where
  same a := by
    rw [flux,turn_smulR,jacobi,turn_site,bond_rotation,turn_zeroL,turn_zeroR,
      add_zero,smul_zero]
  other h := by
    rw [flux,turn_smulR,jacobi,h.site,bond_rotation,turn_zeroR,add_zero,turn_smulL,
      smul_comm,flux]
  herm a := by
    rw [flux,conjTranspose_smul,turn_star,(onsite_hermitian _ _).eq,
      show (bondOp j e)ᴴ = bondOp j e from (pair_herm _ _).eq,
      Complex.star_def,map_ofNat]

lemma flux_eq (a : Axis) (j : Edge 2 → ℝ) (e : Edge 2) (f : Profile) :
    (-2:ℂ) • (bondOp j e ◃ₘ spin (ends e) a f) = (f e.2-f e.1) • flux j e a := by
  rw [turn_opp,spin_pair,turn_addL,turn_smulL,turn_smulL,bond_rotation,flux]
  module

namespace Isotropic
variable (p : Isotropic D R J E j)

def inc (e : E) : ends e.val ⊆ Λ := p.inside e e.property

include p
lemma speed : FiniteSpeed D R (strength 2 R J) := by
  have w := p.nonneg
  refine ⟨by unfold strength; positivity,_,p.total_eq,exchange_herm _ _,exchange_range p.short _,
    exchange_cost p.short w (fun e h _ => p.bound e h)⟩

lemma decompose : D.mat = ∑ e : E, localOp (p.inc e) (bondOp j e) := by
  rw [p.total_eq,exchange_sum,← Finset.sum_coe_sort E]
  exact sum_congr rfl fun e _ => Assembly.inside _ (ends_nonempty _) _

lemma invariant (a : Axis) : spin Λ a 1 ◃ₘ D.mat = 0 := by
  rw [p.decompose,turn_sumR]
  exact sum_eq_zero fun e _ => by rw [← raise_spin,bond_rotation,map_zero]

def filtered (e : E) (a : Axis) := smear D 2 (localOp (p.inc e) (flux j e a))

lemma vector (e : E) : SpinVector (p.filtered e) := by
  apply SpinVector.smeared _ p.invariant
  have h := flux_vector j e
  exact {
    same := fun a => by rw [← raise_spin,h.same,map_zero]
    other := fun y => by rw [← raise_spin,h.other y,map_smul]
    herm := fun a => by rw [← embed_star,h.herm] }

lemma current (a : Axis) (f : Profile) :
    induced D (spin Λ a f) = ∑ e : E, (f e.val.2-f e.val.1) • p.filtered e a := by
  rw [induced,p.decompose,turn_sumL,Finset.smul_sum,map_sum]
  refine sum_congr rfl fun e _ => ?_
  have b : localOp (p.inc e) (bondOp j e) ◃ₘ spin Λ a f =
      localOp (p.inc e) (bondOp j e ◃ₘ spin (ends e) a f) := by
    rw [turn_opp,turn_opp (bondOp _ _),map_neg,raise_spin]
  rw [b,← map_smul,flux_eq,map_smul,map_smul]
  rfl

end Isotropic
end Magnets.Ward
