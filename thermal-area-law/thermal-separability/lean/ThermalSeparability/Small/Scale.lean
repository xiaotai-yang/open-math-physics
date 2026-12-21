import ThermalSeparability.Small.Geometry

/-! Choose the threshold in the geometry lemma before the temperature.
It absorbs the reference dimension and every polynomial volume cost. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

open JointAreaLaws.Box.Window
variable {i j n N : ℕ} {c K U q : ℝ}

structure Remote (D d R N : ℕ) : Prop where
  dim : D ≤ N
  base : 4 ≤ N
  reference : 16*R*(2*log (d:ℝ)) ≤ N
  sizes : ∀ r : ℕ, N ≤ r →
    overhead D d R * (r:ℝ)^(D+2) ≤ exp (r/(16*R:ℝ))

open Filter in
theorem remote (D d : ℕ) (hr : 1 ≤ R) : ∃ N : ℕ, Remote D d R N := by
  let K := overhead D d R
  let w := 16*(R:ℝ)
  have hw : 0 < w := by unfold w;positivity
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((tendsto_exp_div_pow_atTop (D+2)).eventually
    (eventually_ge_atTop (K*w^(D+2))))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (w*x) (w*(2*log (d:ℝ))))
  refine ⟨max (max D 4) N,le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),?_,?_⟩
  · exact ((le_max_right _ _).trans hN.le).trans (Nat.cast_le.mpr (le_max_right _ _))
  intro r h
  have h₀ : 4 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans h)
  have hp : 0 < r := by omega
  have h₁ : w*x ≤ r := (le_max_left _ _).trans
    (hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans h)))
  have e := hx ((r:ℝ)/w) (by exact (le_div_iff₀ hw).mpr ((mul_comm _ _).trans_le h₁))
  rw [le_div_iff₀ (by positivity : 0 < ((r:ℝ)/w)^(D+2)),mul_assoc,←mul_pow,
    mul_div_cancel₀ _ hw.ne'] at e
  exact e

theorem Remote.absorb (h : Remote D d R N) (hr : 1 ≤ R) (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hN : N*n ≤ r) (hj : r ≤ 4*j) (ht : 16*R*T ≤ r) :
    exp (sizeRate d n) * (overhead D d R*(r:ℝ)^(D+2)*exp (-(j:ℝ)/R)) ≤ exp (-2*T) := by
  have ha : N ≤ r := (Nat.le_mul_of_pos_right _ hn).trans hN
  have e : sizeRate d n ≤ (r:ℝ)/(16*R) := by
    rw [le_div_iff₀ (by positivity)]
    have p : (N:ℝ)*n ≤ r := by exact_mod_cast hN
    unfold sizeRate
    linarith only [mul_le_mul_of_nonneg_right h.reference (Nat.cast_nonneg n),p]
  have f := h.sizes _ ha
  have k := overhead_pos D R hd
  apply (mul_le_mul (exp_le_exp.mpr e) (mul_le_mul_of_nonneg_right f (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  have y : (r:ℝ) ≤ 4*j := by exact_mod_cast hj
  field_simp
  linarith

theorem timing (hR : 1 ≤ R) (hd : 1 ≤ d) (hb : 1 ≤ b) (hc : 0 < c)
    (h : Bridge.scale D d R c*b*T = r) (ht : 1 ≤ T) (hi : r ≤ 4*i) (hj : r ≤ 4*j) :
    b ≤ r ∧ R < j ∧ 16*R*T ≤ r ∧ speed D d R*b*T ≤ (j:ℝ)/R ∧ 8*b*T ≤ c*i := by
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₂ : (r:ℝ) ≤ 4*i := by exact_mod_cast hi
  have h₃ : (r:ℝ) ≤ 4*j := by exact_mod_cast hj
  have a := speed_pos D R hd
  have f : 1024*R*(1+speed D d R)*b*T ≤ r := by
    rw [←h];unfold Bridge.scale
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have g : 1024*R*b*T ≤ r := by
    linarith only [f,show 0 ≤ (R:ℝ)*speed D d R*b*T by positivity]
  have x : (R:ℝ) ≤ R*b*T := (le_mul_of_one_le_right (Nat.cast_nonneg R) hb).trans
    (le_mul_of_one_le_right (by positivity) ht)
  have y : b ≤ R*b*T := (le_mul_of_one_le_left (by linarith) h₁).trans
    (le_mul_of_one_le_right (by positivity) ht)
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (R:ℝ) < j)
  · linarith only [g,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (R:ℝ)*T),
      show 0 ≤ (R:ℝ)*T by positivity]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [f,h₃,show 0 ≤ (R:ℝ)*b*T by positivity,
      show 0 ≤ (R:ℝ)*speed D d R*b*T by positivity]
  · have v : 128/c*b*T ≤ r := by
      rw [←h];unfold Bridge.scale
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have u := v.trans h₂
    field_simp at u
    linarith [show 0 ≤ b*T by positivity]

end ThermalSeparability.Small
