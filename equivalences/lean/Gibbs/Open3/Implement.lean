import Gibbs.Open3.Physical
import Gibbs.Open3.Input
import Gibbs.Open3.SpinSum

/-! # Exact representation of the physical partition function -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}
variable {S U : Slab d} {T : ℕ} {P C : Region d} {c : Scales d} {β : ℂ}
namespace Slab
open Open3.Tube
variable {z : ℂ}

def conversion (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d) (w : ℂ) :=
  c.factor w ^ P.card * (S.reference P n c).scale / Open3.multiplier S.sites (density c)

lemma discount_ne (c : Scales d) : (c.t:ℂ) ≠ 1 := by exact_mod_cast c.t_lt.ne

lemma conversion_ne (i : ‖w‖ < 1) : S.conversion P n c w ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (c.factor_ne i.le))
    ((S.reference P n c).scale_ne (discount_ne c))) (multiplier_ne _ (density_pos c))

lemma conversion_diff (i : ‖w‖ < 1) : DifferentiableAt ℂ (S.conversion P n c) w :=
  (((c.factor_diff i.le).pow _).mul_const _).div_const _

namespace Layout
variable (l : Layout S T n C) (a : Steady d (limitCost c) (density c) ε)
  (g : Cover S.sites 2 box)
include l a g

lemma measured_partition (i : ‖z/S.m‖ ≤ 1) (j : ‖β‖ ≤ 3*c.e.K) :
    l.paths.Z (S.sample C c ε) c.t S.m z β =
      spinSum (S.value S.edges (S.family C) (S.side S.edges) c (z/S.m) β)
        (S.detector (S.family C) c ε box (z/S.m) β) /
      Open3.multiplier S.sites (density c) := by
  rw [l.physical,eq_div_iff (multiplier_ne _ (density_pos c)),mul_comm]
  exact ((operate (P := S.family C) a g i j).evaluate l.potential_eq).symm

lemma implement :
    Encoded S C n c (S.detector (S.family C) c ε box) (S.conversion (S.family C) n c)
      l.paths (S.sample C c ε) := by
  have high : 6 ≤ S.m := by rw [l.height_eq,height]; omega
  refine ⟨l.trans a.pos,tests a g l.path_sites,fun _ h => conversion_ne h,
    fun _ h => conversion_diff h,?_,?_⟩
  · intro z j β k
    have i := (scaled high j).le
    have p := (S.lineField (S.family C) n c (z/S.m) β).formula (full S).complete
      l.separate.symm l.path_sites (discount_ne c)
    rw [l.measured_partition a g i k,ordinary_sum S _ n _ i,p,conversion]
    have h : (S.lineField (S.family C) n c (z/S.m) β).scale =
        (S.reference (S.family C) n c).scale := rfl
    rw [h]
    ring
  have i := (scaled high turn_le).le
  have k : ‖(c.e.K:ℂ)‖ ≤ 3*c.e.K := by
    rw [Complex.norm_of_nonneg (zero_le_one.trans c.e.Kpos)]
    linarith [c.e.Kpos]
  have p := (S.reverseField (S.family C) n c (turn/S.m)).formula (full S).complete
    l.separate.symm l.path_sites (discount_ne c)
  rw [l.measured_partition a g i k,special_sum S _ n _ i,p,conversion]
  have h : (S.reverseField (S.family C) n c (turn/S.m)).scale =
      (S.reference (S.family C) n c).scale := rfl
  rw [h]
  ring

end Layout
end Slab
end Gibbs.Open3
