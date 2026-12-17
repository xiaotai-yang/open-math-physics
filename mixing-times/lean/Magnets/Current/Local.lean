import Magnets.Current.Average
import Gibbs.Hamiltonian.Locality

/-!
# Exponential locality of the divided difference

An oscillation estimate is used pointwise before summing. In particular the
constant will be linear in the number of sites in the initial support.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}

open CKG

def filterRate (R : ℕ) (J : ℝ) := Modes.reduced (4*hamCost 2 R J)

lemma filterRate_pos (R : ℕ) (p : 0 ≤ J) : 0 < filterRate R J :=
  Modes.reduced_pos (mul_nonneg (by norm_num) (hamCost_nonneg _ _ p))

structure FiniteSpeed (D : Energy (Bits Λ)) (R : ℕ) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  terms : ∃ G : Interaction 2, D.mat = total Λ G ∧ HermitianOn Λ G ∧
    RangeOn Λ G R ∧ Incident Λ G J

lemma FiniteSpeed.rotate (p : FiniteSpeed D R J) (s : S.Nonempty) (i : S ⊆ Λ)
    (Y : Op (Bits S)) (t : ℝ) :
    Localized 1 s (8*‖Y‖*exp (4 * hamCost 2 R J * |t|)) (D.rotate t (localOp i Y)) := by
  obtain ⟨G,h,e,r,k⟩ := p.terms
  obtain ⟨b,hb,m⟩ := sign_choice t
  have a := ham_propagate r k p.nonneg e hb s i Y (abs_nonneg t)
  rwa [← h,Energy.flow_eq_rotate,m] at a

lemma FiniteSpeed.localized (p : FiniteSpeed D R J) (s : S.Nonempty) (i : S ⊆ Λ)
    (Y : Op (Bits S)) :
    Localized (filterRate R J) s (10*filterCost*‖Y‖) (smear D 2 (localOp i Y)) := by
  intro x hx
  have v := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hamCost_nonneg 2 R p.nonneg)
  have e := decay_pos (filterRate R J) s x
  have b : Slow D (osc Λ x) (localOp i Y)
      ((8*‖Y‖+2*‖Y‖)*Gibbs.decay (filterRate R J) s x) := by
    intro t
    have k := (osc_norm _ hx _).trans
      (mul_le_mul_of_nonneg_left ((D.rotate_norm t _).trans (localOp_norm i Y)) zero_le_two)
    apply time_split v (Nat.cast_nonneg (Gibbs.radius s x))
      (by positivity : (0:ℝ) ≤ 8*‖Y‖) (by positivity) _ k
    apply (p.rotate s i Y t x hx).trans
    rw [Gibbs.decay,mul_right_comm]
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) (Gibbs.radius s x)]
  exact (b.filtered (by positivity)).trans_eq (by ring)

lemma FiniteSpeed.tails (R : ℕ) (j : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ S : Region 2} {D : Energy (Bits Λ)}, FiniteSpeed D R J →
      ∀ (_s : S.Nonempty) (i : S ⊆ Λ) (Y : Op (Bits S)) (r : ℕ),
      ∑ x ∈ Λ \ hood Λ S r, ‖osc Λ x (smear D 2 (localOp i Y))‖ ≤
        C * S.card * ‖Y‖ * exp (-(filterRate R J/2)*r) := by
  have a := filterRate_pos R j
  obtain ⟨C,hC,l⟩ := decay_tail 2 a
  have u := filterCost_nonneg
  refine ⟨10*filterCost*C+1,by positivity,fun {Λ S D} p s i Y r => ?_⟩
  have g (x) (hx : x ∈ Λ \ hood Λ S r) : r ≤ Gibbs.radius s x :=
    (lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 ((radius_iff s (mem_sdiff.mp hx).1).mp h))).le
  apply (sum_le_sum fun x k => p.localized s i Y x (mem_sdiff.mp k).1).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (l s _ r g) (by positivity : 0 ≤ 10*filterCost*‖Y‖)).trans
  calc
    _ = 10*filterCost*C * S.card * ‖Y‖ * exp (-(filterRate R J/2)*r) := by ring
    _ ≤ _ := by gcongr; linarith

end Magnets.Ward
