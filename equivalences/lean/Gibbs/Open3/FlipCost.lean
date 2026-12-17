import Gibbs.Open3.SideLoss

/-! # Recovering the sum of all interior gains with a side error -/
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
variable {e : Economy d}

def side (S : Slab d) (E : Region d) := (S.checks E).read (S.sheet 1)

def Inside (S : Slab d) (E : Region d) (T n : ℕ) (C : Region d) :=
  ∀ x ∈ C, clear T n (S.side E) x ∧ S.interior T n x

lemma Inside.all (p : S.Inside E T n C) : S.chosen T n (S.side E) C = C :=
  filter_true_of_mem p

lemma Tracks.flip (a : Tracks S E e.T H.n H.paths C) (z : H.code = S.checks E)
    (p : S.Inside E e.T H.n C) (h : e.Admits H M) (o : H.offset = zeros S.sites) :
    (∑ x ∈ C, H.response M (S.sheet 1) (S.tube e.T H.n x)) -
      (2*(e.W * (S.side E).card)+3) ≤
      log ‖(H.adjust (S.sheet 1)).small M ∅‖ - log ‖H.small M ∅‖ := by
  let s := S.sheet 1
  let b := fun x => -H.response M s (S.tube e.T H.n x)
  have f : Motion S E (S.side E) s (H.loss M s) := by
    refine ⟨rfl,?_⟩
    intro Q i _ u k m
    exact loss_zero h.simple o i (by rw [z];exact k) m
  have g := (a.account (τ := b) f (fun _ _ =>
    (loss_eq h.regular h.simple h.gas o hood_sub s).le)).total
      (loss_control h.regular h.simple h.gas h.fast s) h.box.tails e.toll
  rw [p.all,loss_log h.regular h.simple h.gas] at g
  unfold b at g
  rw [sum_neg_distrib] at g
  unfold s at g
  linarith

end Slab
end Gibbs.Open3
