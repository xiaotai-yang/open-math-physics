import Magnets.AxisOrder.Weight

/-! # A jump only releases the tests in its own neighborhood -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
  {I E : Finset ι} {L J : Finset κ} {j : κ} {w : ℝ}

namespace Model
variable (M : Model F E L D)

def Smaller (I : Finset ι) (w g q a : ℝ) :=
  ∀ J ⊂ I, Dominates F (M.all w g) (M.mask J) q a J.card

lemma disturb (h : I ⊆ E) (k : j ∈ M.hit I) (u : 0 < q) (b : q ≤ 1)
    (l : M.Smaller I w g q a) (p : 0 ≤ s) (v : Bright F Y)
    (x : Bright F (heat (M.all w g) s)) :
    q^D * tr (M.mask I * M.jump j * heat (M.all w g) s * Y) ≤
      profile q a s ^ I.card * (4 * tr (heat (M.all w g) s * Y)) := by
  have j₀ := M.hit_sub I k
  have m := M.keep_lt k
  have c := M.far _ (m.1.trans h) j j₀ fun i r => (mem_filter.mp r).2
  have z := M.jump_ok _ j₀
  let X := heat (M.all w g) s
  let P := M.mask (M.keep I j)
  let T := M.jump j
  have t : tr (M.mask I*T*X*Y) ≤ tr (P*X*(Y*T)) := by
    have e := tr_mono (M.mono _ h _ m.1) (((z.mul x).mul v).direct)
    simp only [←Matrix.mul_assoc,c.eq] at e
    exact e.trans_eq (by rw [←Matrix.mul_assoc (P*X) Y T,tr_mul _ T];simp only [Matrix.mul_assoc];rfl)
  have i : tr (X*(Y*T)) ≤ 4 * tr (X*Y) := by
    rw [←Matrix.mul_assoc,tr_mul _ T]
    exact M.jump_upper _ j₀ (x.mul v)
  have e := t.trans ((l _ m p (v.mul z)).trans
    (mul_le_mul_of_nonneg_left i (pow_nonneg (u.le.trans (profile_bound a s)) _)))
  exact (mul_le_mul_of_nonneg_left e (pow_nonneg u.le D)).trans
    (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (price u b (profile_bound a s) m.1 (M.removed_le h j₀))
        (mul_nonneg (by norm_num) (x.mul v).trace))

lemma expenses (h : I ⊆ E) (u : 0 < q) (b : q ≤ 1)
    (r : 0 ≤ g) (e : 4*g*D ≤ a*q^D)
    (l : M.Smaller I w g q a) (p : 0 ≤ s) (v : Bright F Y)
    (x : Bright F (heat (M.all w g) s)) :
    tr (M.mask I * M.part I (M.hit I) w g * heat (M.all w g) s * Y) ≤
      a * I.card * profile q a s ^ I.card * tr (heat (M.all w g) s * Y) := by
  let X := heat (M.all w g) s
  have n := u.le.trans (profile_bound a s)
  have z : 0 ≤ tr (X*Y) := (x.mul v).trace
  have v₀ := sum_le_card_nsmul _ _ _ (fun j k => M.disturb h k u b l p v x)
  rw [←mul_sum,nsmul_eq_mul] at v₀
  have m : ((M.hit I).card:ℝ) ≤ I.card * (D:ℝ) := by exact_mod_cast M.hit_le h
  have y := mul_le_mul_of_nonneg_left
    (v₀.trans (mul_le_mul_of_nonneg_right m
      (mul_nonneg (pow_nonneg n _) (mul_nonneg (by norm_num) z)))) r
  rw [M.selected h]
  apply le_of_mul_le_mul_left _ (pow_pos u D)
  rw [mul_left_comm (q^D) g]
  apply y.trans
  linarith only [mul_le_mul_of_nonneg_right e
    (show 0 ≤ (I.card:ℝ) * profile q a s ^ I.card * tr (X*Y) by positivity)]

end Model
end Magnets.AxisOrder
