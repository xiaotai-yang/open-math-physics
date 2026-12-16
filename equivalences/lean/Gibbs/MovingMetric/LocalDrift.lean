import Gibbs.MovingMetric.Localization

/-! # Bound the site moment of the commutator with the full drift -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}

def ask (d p : ℕ) := DecaySpace.order p (step d)

lemma enough (d p : ℕ) : p ≤ ask d p := by
  unfold ask DecaySpace.order
  omega

def pushFee (d p : ℕ) (a : ℝ) := 3 * DecaySpace.fee (ask d p) 1 a * Weight.budget d

lemma pushFee_pos (d p : ℕ) (v : 0 < a) : 0 < pushFee d p a :=
  mul_pos (mul_pos (by norm_num) (DecaySpace.fee_pos _ zero_lt_one v)) (budget_pos _)

lemma small_push (e : Reach.Estimates F (ask d p) r a) (k : H ∈ F)
    (t : Tiny (Layout.data d) x (ask d p) b A) :
    Tiny (Layout.data d) x p (pushFee d p a*b) (push H A) := by
  let Q := DecaySpace.fee (ask d p) b a
  have z (i : H.sites) (j : Axis) :
      Tiny (Layout.data d) x p (Q * w (step d) x i.val)
        (Lift.bracket (Synthesis.driftOp H.energy (onsite H.sites (i,j)))ᴴ A) := by
    have v := DecaySpace.bracket (p:=p) (q:=step d) t (Moment.star (e.loss k i j))
    simpa only [norm_neg,norm_one,one_mul,neg_one_smul,Lift.bracket,neg_sub]
      using Moment.scale v (-1)
  have z' (i : H.sites) : Tiny (Layout.data d) x p (3*Q*w (step d) x i.val)
      (∑ j : Axis, Lift.bracket (Synthesis.driftOp H.energy (onsite H.sites (i,j)))ᴴ A) := by
    simpa only [card_univ,Axis,Fintype.card_fin,Nat.cast_ofNat,←mul_assoc]
      using Moment.const_sum (X:=univ) (fun j _ => z i j)
  rw [push,Fintype.sum_prod_type]
  refine Moment.mono (Moment.sum (X:=univ) fun y _ => z' y) ?_
  rw [←Finset.mul_sum]
  have q : 0 ≤ Q := by
    have := Moment.nonneg t
    have := e.coef
    unfold Q DecaySpace.fee
    positivity
  exact (mul_le_mul_of_nonneg_left (Weight.row _ _) (by positivity : 0 ≤ 3*Q)).trans_eq
    (by unfold pushFee Q DecaySpace.fee;ring)

end Gibbs.MovingMetric
