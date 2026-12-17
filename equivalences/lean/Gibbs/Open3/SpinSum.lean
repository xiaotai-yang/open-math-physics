import Gibbs.Open3.FlipEnergy
import Gibbs.Open3.CutLaw

/-! # Finite Boltzmann sums with an arbitrary mask function -/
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

def spinSum (h : Bits Λ → ℂ) (M : Sensor Λ) :=
  ∑ s, ∑ X ∈ Λ.powerset, Complex.exp (-h s) * M X s

def cutFactor (U : Slab d) (E P : Region d) (c : Scales d) :=
  c.factor 0 ^ (P ∩ U.sites).card * pinScale (U.checks E) (P ∩ U.sites) c.t

lemma cutFactor_ne (U : Slab d) (E P : Region d) (c : Scales d) : U.cutFactor E P c ≠ 0 := by
  have h : ‖(0:ℂ)‖ ≤ 1 := by simp
  have j := c.plus_ne h
  rw [fugacity_zero] at j
  exact mul_ne_zero (pow_ne_zero _ (c.factor_ne h)) (pow_ne_zero _ j)

theorem Layout.cut_sum (l : Layout S T n C) (u : Within U S) (c : Scales d) (M : Sensor U.sites) :
    spinSum (U.value S.edges (S.family C ∩ U.sites) (S.side S.edges ∩ U.sites) c 0 0) M =
      U.cutFactor S.edges (S.family C) c * (U.realBath S.edges (S.family C) n c).raw M := by
  have i : ‖(0:ℂ)‖ ≤ 1 := by simp
  have j := c.plus_ne i
  rw [fugacity_zero] at j
  rw [spinSum,Bath.raw,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro X _
  rw [path_weight i,fugacity_zero,pin_fields (l.pinned_fields u) j]
  simp only [cutFactor,Bath.summand,realBath,remaining,integrand,Parity.add_zero,
    Scales.t,neg_zero,zero_mul,Complex.exp_zero]
  ring

theorem ordinary_sum (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (i : ‖w‖ ≤ 1) (β : ℂ) (M : Sensor S.sites) :
    spinSum (S.value S.edges P (S.side S.edges) c w β) M =
      c.factor w ^ P.card * (front (S.side S.edges) β *
        (S.lineField P n c w β).raw M) := by
  rw [spinSum,Bath.raw,mul_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [S.line_value P n c i β s]
  simp only [Bath.summand,lineField,integrand,Parity.add_zero]
  ring

theorem special_sum (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (i : ‖w‖ ≤ 1) (M : Sensor S.sites) :
    spinSum (S.value S.edges P (S.side S.edges) c w c.e.K) M =
      c.factor w ^ P.card * (S.reverseField P n c w).raw M := by
  symm
  rw [spinSum,Bath.raw,mul_sum]
  apply sum_bij' (fun s _ => s ⊻ S.sheet 1) (fun s _ => s ⊻ S.sheet 1)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => Parity.invol _ _
  · exact fun _ _ => Parity.invol _ _
  intro s _
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [S.sheet_value_eq P n c i s]
  simp only [Bath.summand,reverseField,Bath.adjust,drive,reference,integrand]
  ring

end Slab
end Gibbs.Open3
