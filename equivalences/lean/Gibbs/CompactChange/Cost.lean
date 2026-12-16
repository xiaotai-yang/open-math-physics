import Gibbs.CompactChange.Joint
import Gibbs.Analysis.Roots

/-! # Costs of a compact change are uniform in the total volume -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma costs (b : Bounds F R J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ H ∈ F, ∀ {I : Region d} (s : ℕ),
      I ⊆ H.sites → I.Nonempty → Small I (a*s) →
      cost H (hood H.sites I (3*s)) R J s ≤ K*exp (-c*s) ∧
      predict_cost H I R J s ≤ 4 * sqrt (2 * sqrt (K*exp (-c*s))) := by
  obtain ⟨K,c,p,q,t⟩ := window_decay d R b.nonneg (a+6)
  refine ⟨K,c,p,q,?_⟩
  intro H v I s i x y
  let U := hood H.sites I (3*s)
  let T := hood H.sites I s
  have e : Small U ((a+6)*s) := small_fatten (t := 3) y (Subset.refl U)
  have m := small_card e (x.mono (sub_hood i))
  have u : T ⊆ U := hood_mono (by omega)
  have h := b.incident H v
  refine ⟨t s s le_rfl _ m _ (cut_budget hood_sub h),?_⟩
  unfold predict_cost recoveryError
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (t s s le_rfl _ ((card_le_card u).trans m) _ (cut_budget hood_sub h)))
    zero_le_two)) (by norm_num)

def changeBound (u v : ℝ) := 2*v + 2*sqrt (2*(u+4*sqrt (2*sqrt v)))

lemma change_bound {u v : ℕ → ℝ → ℝ} {p : ℕ} (k : DecayAt (2*p) u)
    (h : DecayAt (4*(2*p)) v) :
    DecayAt p (fun s b => changeBound (u s b) (v s b)) := by
  have j : DecayAt (2*(2*(2*p))) v := h.weaken (by omega)
  have t := ((j.root.scale zero_lt_two).root.scale (by norm_num : (0:ℝ)<4))
  exact ((h.weaken (by omega : p ≤ 4*(2*p))).scale zero_lt_two).add
    (((k.add t).scale zero_lt_two).root.scale zero_lt_two)

lemma change.relax (u : change H I s δ) (q : δ ≤ ε) : change H I s ε :=
  fun E => (Within.relax (u E) q)

lemma change_step (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites) (x : I.Nonempty)
    (y : Small I (a*s)) (p : 0 ≤ δ) (w : BoundaryAt F (a+4) s δ)
    (z : cost H (hood H.sites I (3*s)) R J s ≤ ε ∧
      predict_cost H I R J s ≤ 4 * sqrt (2 * sqrt ε)) :
    change H I s (changeBound δ ε) := by
  apply (outer_double b v i x y p w).relax
  unfold changeBound
  gcongr <;> first | exact z.1 | exact z.2

end CompactChange
end Gibbs
