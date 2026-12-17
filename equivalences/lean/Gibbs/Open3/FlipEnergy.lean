import Gibbs.Open3.CrossLine
import Gibbs.Open3.Encoded

/-! # Boltzmann weights at an arbitrary side field and the real endpoint K -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K J : ℝ}

open Real Open3.Tube
variable {c : Scales d} {w β : ℂ} {s : Bits U.sites}

open scoped symmDiff
variable {v : Bits S.sites}

lemma side_identity (S : Slab d) (P : Region d) (c : Scales d) (w β : ℂ)
    (v : Bits S.sites) (n : ℕ) :
    let J := S.lineField P n c w β
    (∏ x ∈ (S.checks S.edges).read v, S.price S.edges c x) *
      Complex.exp (-β * moment (S.side S.edges) v) =
      front (S.side S.edges) β * ∏ x ∈ J.code.read v, J.price x := by
  have h : ((S.checks S.edges).read v).filter (· ∈ S.side S.edges) =
      (S.checks S.edges).read v ∩ S.side S.edges := by ext;simp
  simp only [lineField,sidePrice,prod_mul_distrib,← prod_filter,h,prod_const,front,
    ← Complex.exp_nat_mul,S.side_moment]
  rw [mul_left_comm (Complex.exp _),← Complex.exp_add]
  congr 2
  ring

lemma sheet_identity (S : Slab d) (c : Scales d) (v : Bits S.sites) :
    (∏ x ∈ (S.checks S.edges).read v, S.price S.edges c x) *
      Complex.exp (-(c.e.K:ℂ) * moment (S.side S.edges) v) =
      ∏ x ∈ (S.checks S.edges).read (v ⊻ S.sheet 1), S.price S.edges c x := by
  rw [← payment,← payment,← Complex.exp_add,← mul_add,S.flip_count]

lemma line_value (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (i : ‖w‖ ≤ 1) (β : ℂ) (v : Bits S.sites) :
    let J := S.lineField P n c w β
    Complex.exp (-S.value S.edges P (S.side S.edges) c w β v) =
      c.factor w ^ P.card * (front (S.side S.edges) β *
        ((∏ x ∈ J.code.read v, J.price x) * product P (fugacity c.α w) (phase v))) := by
  dsimp only
  rw [path_weight i,mul_assoc (c.factor w ^ _),mul_right_comm (∏ x ∈ _, _) _ (Complex.exp _),
    S.side_identity P c w β v n,mul_assoc (front ..)]

lemma sheet_value_eq (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (i : ‖w‖ ≤ 1) (v : Bits S.sites) :
    let J := S.reverseField P n c w
    Complex.exp (-S.value S.edges P (S.side S.edges) c w c.e.K (v ⊻ S.sheet 1)) =
      c.factor w ^ P.card * ((∏ x ∈ J.code.read v, J.price x) *
        product P (fugacity c.α w) (phase (v ⊻ S.sheet 1))) := by
  dsimp only
  rw [path_weight i,mul_assoc (c.factor w ^ _),mul_right_comm (∏ x ∈ _, _) _ (Complex.exp _),
    S.sheet_identity,Parity.invol]
  rfl

end Slab
end Gibbs.Open3
