import ThermalSeparability.SmallSeparation
import ThermalSeparability.Temperature

/-!
# Separation with prescribed marginals

The proof first combines the strip and small-end conclusions with a
polynomial prefactor. The universal diameter bound reduces its power
to one half. Exact separability near zero and a change of rate then
give the displayed all-temperature estimate.
-/
noncomputable section
namespace ThermalSeparability
open Gibbs JointAreaLaws Real Finset

theorem separation_polynomial : PolynomialLaw (fun D => 2*D+1) := by
  intro D d R hR
  obtain ⟨N,M,c,hN,hM,hc,small⟩ := small_separation D d R hR
  obtain ⟨L,w,hL,hw,strip⟩ := strip_separation D d R hR
  let K := L*(1+prefactor D N)*exp w
  have hK : 0 < K := by unfold K;positivity
  refine ⟨max M K,min c w,lt_max_of_lt_left hM,lt_min hc hw,?_⟩
  intro b hb Λ H A C r dis gap
  let a := area Λ A C
  have ha : 1 ≤ a := area_pos dis gap
  have h₀ := zero_lt_one.trans_le hb
  rcases geometry hN dis gap with hs|⟨n,far⟩
  · obtain ⟨P⟩ := hs
    obtain ⟨x,hx,y,hy,_⟩ := gap.1
    have e := strip _ hb Λ H A C _ _ P ⟨x,hx⟩ ⟨y,hy⟩ dis
    have u := Canonical.shift_length (gap_pos dis gap) hb hw.le
    apply e.mono
    calc
      _ ≤ L*((1+prefactor D N)*(a:ℝ)^(2*D+1))*(exp w*exp (-w*r/b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Canonical.width_le ha D N) hL.le)
          u (exp_pos _).le (by positivity)
      _ = K*(a:ℝ)^(2*D+1)*exp (-w*r/b) := by unfold K;ring
      _ ≤ max M K*(a:ℝ)^(2*D+1)*exp (-min c w*r/b) := by gcongr <;> simp
  · have h := (Nat.mul_le_mul_left N n).trans far.le
    apply (small _ hb Λ H A C r dis gap h).mono
    have hn : ((min A.card C.card:ℕ):ℝ) ≤ (a:ℝ)^(2*D+1) := by
      have v := dim_pos dis gap
      exact_mod_cast (n.trans (Nat.pow_le_pow_right ha (by omega : 2 ≤ 2*D+1)))
    change M*_ * _ ≤ max M K*(a:ℝ)^(2*D+1)*_
    gcongr <;> simp

/-- The low-temperature statement in terms of the dimensionless
interaction strength, including the endpoint b = 1. -/
theorem low_temperature : LowTemperatureLaw :=
  cold_of_polynomial (fun _ => by omega) separation_polynomial

/-- Theorem 1. The joint state has an ordinary finite convex combination
of product states with the same two marginals and the prescribed error. -/
theorem thermal_separation : SeparationLaw := all_temperatures low_temperature

end ThermalSeparability
