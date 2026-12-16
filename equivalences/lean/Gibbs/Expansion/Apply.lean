import Gibbs.Expansion.Letters

/-! # Solving the full system with a single inverse -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Expansion
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {O : H.sites → Joint H G} {N : H.sites → H.sites → Axis → ℝ → Joint H G}


def combine (H : Sample d) (G : Layout d)
    (U : Kernel H.sites (Block H × G.V H.sites)) (M : ListCoeff H G) : ListCoeff H G :=
  fun j u => Feedback.mul U (M j u)

lemma distribute (B : Bins r ε) (W : Joint H G) (U : Kernel H.sites (Block H × G.V H.sites))
    (M : ListCoeff H G) (i : H.sites) :
    action U (assemble B W M) i = assemble B W (combine H G U M) i := by
  simp only [action,assemble,combine,Feedback.mul,Finset.sum_mul,Finset.mul_sum,Matrix.mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

def loss (d p q s : ℕ) (b : ℝ) := 3*(3*3^need d p q)*fixed s q b*Weight.budget d

lemma loss_pos (d p q s : ℕ) (h : 0 < b) : 0 < loss d p q s b :=
  mul_pos (mul_pos (by positivity) (fixed_pos h _ _)) (budget_pos _)

def order (d p q : ℕ) := p + need d p (need d p q)

theorem remove (h : ∀ i : H.sites, Reduces B w W T i.val s (order d p q) b
    (threshold d p (need d p q)) (O i) (N i)) (l : 0 < b) :
    ∃ M : ListCoeff H G,
      (∀ j u, Control (plus G) H.sites p q (loss d p q s b) (M j u)) ∧
      ∀ i : H.sites, ∀ Y : Op (Block H),
        point H w i.val * input W T Y = assemble B W M i * input W T Y := by
  obtain ⟨U,c,g⟩ := absorb (D:=plus G) (p:=p) (q:=need d p q) (E:=O) (v:=w)
    (fun i => (h i).small) (fun i => (h i).kills)
  refine ⟨combine H G U (fill H G s N),fun j u => Feedback.product c
    (in_window h l (Nat.le_add_right _ _) q j u) (by positivity) (fixed_pos l _ _).le,?_⟩
  intro i Y
  rw [←distribute]
  apply g
  intro z
  rw [←padded]
  exact (h z).acts Y

end Gibbs.Expansion
