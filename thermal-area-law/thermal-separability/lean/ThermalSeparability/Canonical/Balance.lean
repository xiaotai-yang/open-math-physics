import ThermalSeparability.Rotation.Bound

/-! All information and interaction costs of the strip enter through
one parameter B. With h the final averaging width, the two time windows
are h² and h⁴. All integrated squared errors are O(B h²). -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Rotation Columns Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

def movingConstant := 4096*((1+varCost) + 6*(4*gaussCost + 64 + 6))
def finalConstant := 64*(movingConstant + 2*Analysis.loss + 16)

theorem moving_pos : 0 < movingConstant := by
  have := gaussCost_pos; have := varCost_pos
  unfold movingConstant;positivity

theorem final_pos : 0 < finalConstant := by
  have := moving_pos; have := Analysis.loss_pos
  unfold finalConstant;positivity

variable {h B E x a b y K n : ℝ}

theorem moving (hh : 0 < h) (hb : 1 ≤ B) (he : E ≤ 1) (ha : a ≤ gaussCost*(B*h^2)) :
    4096*((1+varCost)*h^6/h^4 + 6*(4*a + 64*h^4/h^2 + 6*E*h^2)) ≤ movingConstant*B*h^2 := by
  rw [show (1+varCost)*h^6/h^4 = (1+varCost)*h^2 by field_simp,
    show 64*h^4/h^2 = 64*h^2 by field_simp]
  have e := mul_le_mul_of_nonneg_right he (sq_nonneg h)
  have k := mul_le_mul_of_nonneg_right hb (sq_nonneg h)
  have z := mul_le_mul_of_nonneg_left k varCost_pos.le
  unfold movingConstant
  linarith only [ha,e,k,z]

theorem balance (hx : 0 < x) (hvx : h = 1/x^2) (hh : h ≤ 1) (hb : 1 ≤ B)
    (ha : a ≤ B) (hg : b ≤ B) (hk : K ≤ B*n^2) (hn : 0 < n)
    (hy : h*y^2 ≤ 64*(movingConstant*B*h^2 + Analysis.loss*h^2*(a+b) +
      h*(16*K*(h/n)^2))) :
    y ≤ √(finalConstant*B)/x := by
  have hp : 0 < h := by rw [hvx];positivity
  have hB := zero_lt_one.trans_le hb
  have p := final_pos
  have hv : 16*K*(h/n)^2 ≤ 16*B*h^2 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 16))
      (sq_nonneg _)).trans_eq
    field_simp
  have hc := mul_le_mul_of_nonneg_left (add_le_add ha hg)
    (mul_nonneg Analysis.loss_pos.le (sq_nonneg h))
  have hr : h*y^2 ≤ finalConstant*B*h^2 := by
    unfold finalConstant
    linarith only [hy,hc,(mul_le_mul_of_nonneg_left hv hp.le).trans
      (mul_le_of_le_one_left (by positivity) hh)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,sq_sqrt (by positivity),div_eq_mul_one_div,← hvx]
  apply (mul_le_mul_iff_right₀ hp).mp
  exact hr.trans_eq (by ring)

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] [Nonempty A]
  {ρ : State (A × C)} {P Q N : Powers.Site C} {L : List (Powers.Site C)}
  {U V : ℝ → Op (A × C)} {E' T : ℝ}

theorem comparison (hp : ρ.Faithful) (hx : 0 < x) (he : h = 1/x^2) (hh : h ≤ 1/2) (hb : 1 ≤ B)
    (pq : P.Before Q) (pn : P.Before N) (hl : nested L) (hne : L ≠ [])
    (hq : ∀ R ∈ L, R.Before N)
    (hk : Powers.Budget (L.map (bare A)) (ρ.eval log) K)
    (hK : 0 ≤ K) (hc : K ≤ B*(L.length:ℝ)^2)
    (ht : Typical.residue ρ P - Typical.residue ρ Q ≤ B*h^2)
    (ha : Typical.residue ρ P - Typical.residue ρ N ≤ B) (hr : bill ρ N L ≤ B)
    (small : FlowOn ρ (P.add A) (Q.add A) U (h^2) E) (hs : E ≤ 1)
    (large : FlowOn ρ (P.add A) (N.add A) V T E')
    (g : Precision (h^4) T E' (h^6) (h^6)) :
    kms (ρ.relabel (N.add A).split) ≤ √(finalConstant*B)/x := by
  have h0 : 0 < h := by rw [he];positivity
  have h1 : h ≤ 1 := by linarith
  have hn : 0 < (L.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hd : (∫ v in -(h/2)..h/2, Columns.distance ρ (N.add A) (reset ρ P) v) ≤
      movingConstant*B*h^2 := by
    have r := integrated hp (reset_balanced hp Q) (reset_balanced hp P)
      (reset_inside ρ Q) (reset_covariant ρ Q) (reset_inside ρ P) pq.add small pn.add large g
      (by positivity) (by nlinarith) (pow_le_of_le_one h0.le h1 (by decide)) hh
    exact r.trans (moving h0 hb hs ((initial_average hp pq).trans
      (mul_le_mul_of_nonneg_left ht gaussCost_pos.le)))
  exact balance hx he h1 hb ha hr hc hn (Rotation.bound hp pn hl hne hq hk hK h0 h1 hd)

end ThermalSeparability.Canonical
