import Gibbs.Open3.SidePoint

/-! # Side errors in the normalized partition sum -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

open Bath
variable {H J : Bath S.sites} {M N : Sensor S.sites} {U : ListOf d}
  {τ : Site d → ℝ} {g g' : Gas.Parameters d 50 480} {K W : ℝ}

open Real
variable {e : Economy d} {b : ℝ}

variable {ρ L₀ : ℝ}

def score (H : Bath S.sites) (M : Sensor S.sites) (J : Bath S.sites) (N : Sensor S.sites)
    (ρ : ℝ) := exp ρ * ‖J.sum N‖ / ‖H.small M ∅‖

lemma total_upper {x y z u v : ℝ} (h : 0 < x) (k : y ≤ x * exp v) (r : z ≤ y * exp u)
    (i : ρ+v+u ≤ L₀) : exp ρ * z / x ≤ exp L₀ := by
  rw [div_le_iff₀ h,mul_comm (exp L₀)]
  refine (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_right k (exp_pos _).le))
    (exp_pos ρ).le).trans ?_
  rw [mul_assoc x,mul_left_comm,← exp_add,← exp_add,← add_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr i) h.le

lemma total_lower {x y z u v : ℝ} (h : 0 < x) (k : x ≤ y * exp v) (r : y * exp u ≤ z)
    (i : L₀+v ≤ ρ+u) : exp L₀ ≤ exp ρ * z / x := by
  have p : 0 ≤ y := nonneg_of_mul_nonneg_left (h.le.trans k) (exp_pos _)
  rw [le_div_iff₀ h]
  refine (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left r (exp_pos _).le))
  rw [mul_left_comm (exp L₀),mul_left_comm (exp ρ),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr i) p

namespace Point
variable (a : Point S E C e H M)
include a

theorem upper (j : e.Admits J N) (p : Edit H J M N (S.side E))
    (u : J.code.cells ⊆ J.allowedSites ∪ S.side E)
    (q : J.Priced (S.side E) e.K (6*e.K))
    (r : ρ ≤ 3*e.K*(S.side E).card)
    (pos : ∀ x ∈ C, 0 ≤ τ x)
    (bound : ∀ x ∈ C, H.response M (S.sheet 1) (S.tube e.T H.n x) ≤ τ x) :
    score H M J N ρ ≤ exp ((∑ x ∈ C, τ x) + penalty e (S.side E).card) := by
  have b := a.edited p j
  have k := b.tracks.sum_upper b.code j pos
    (fun x i _ => (a.equal p i).symm.le.trans (bound x i)) u q
  apply total_upper a.positive (p.symm.le j a.ready) k
  unfold penalty
  linarith [mul_nonneg e.Wpos.le (Nat.cast_nonneg (α := ℝ) (S.side E).card)]

theorem base (j : e.Admits J N) (p : Edit H J M N (S.side E))
    (l : RealLaw J N) (r : -(3*e.K*(S.side E).card) ≤ ρ) :
    exp (-penalty e (S.side E).card) ≤ score H M J N ρ := by
  apply total_lower (u := 0) a.positive (p.le a.ready j) (by simpa using small_ge l)
  unfold penalty
  have v := Nat.cast_nonneg (α := ℝ) (S.side E).card
  linarith [mul_nonneg e.Wpos.le v,mul_le_mul_of_nonneg_right e.Kpos v]

theorem flip (j : e.Admits J N) (p : Edit (H.adjust (S.sheet 1)) J M N (S.side E))
    (u : J.code.cells ⊆ J.allowedSites) (q : ∀ x ∈ J.code.cells, ‖J.price x‖ ≤ exp (-e.K))
    (o : H.offset = zeros S.sites)
    (pos : ∀ x ∈ C, 0 ≤ H.response M (S.sheet 1) (S.tube e.T H.n x)) :
    exp ((∑ x ∈ C, H.response M (S.sheet 1) (S.tube e.T H.n x)) -
      penalty e (S.side E).card) ≤ score H M J N 0 := by
  let s := S.sheet 1
  have b := a.changed s
  have c := b.edited p j
  have f := c.tracks.sum_lower c.code j (fun x i _ => by
    rw [← b.equal p i]
    exact (reverse_eq o x e.T).le.trans (neg_nonpos.mpr (pos x i))) u q
  let R := (2*(e.W*(S.side E).card)+3) -
    (∑ x ∈ C, H.response M s (S.tube e.T H.n x))
  have k : ‖H.small M ∅‖ ≤ ‖(H.adjust s).small M ∅‖ * exp R := by
    have v := a.tracks.flip a.code a.inside a.ready o
    rw [← log_le_log_iff a.positive (mul_pos b.positive (exp_pos _)),
      log_mul b.positive.ne' (exp_pos _).ne',log_exp]
    unfold R s
    linarith
  have t := k.trans (mul_le_mul_of_nonneg_right (p.le b.ready j) (exp_pos _).le)
  rw [mul_assoc,← exp_add] at t
  apply total_lower a.positive t f
  unfold penalty R s
  have v := Nat.cast_nonneg (α := ℝ) (S.side E).card
  linarith [mul_le_mul_of_nonneg_right e.Kpos v]

end Point
end Slab
end Gibbs.Open3
