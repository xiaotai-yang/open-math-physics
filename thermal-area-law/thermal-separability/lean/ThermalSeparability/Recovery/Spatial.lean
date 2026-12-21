import ThermalSeparability.Recovery.Full
import ThermalSeparability.Canonical

/-! Recovery with the original physical reference and every mirror
register present. The first statement applies to the intermediate
range of strip lengths. The second applies to every distance. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Recovery
variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

def Recovers (ρ : State ((A × B) × G)) (ε : ℝ) :=
  ∃ V : Matrix ((B × G) × G) B ℂ, Vᴴ * V = 1 ∧
    trNorm (full ρ - pure (initial ρ * Vᵀ)) ≤ ε

theorem from_kms {ρ : State ((A × B) × G)} {x : ℝ} (h : kms ρ ≤ x) :
    Recovers ρ (2*√x) := by
  obtain ⟨V,hV,_,s⟩ := full_recovery ρ
  exact ⟨V,hV,s.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by norm_num))⟩

theorem mono {ρ : State ((A × B) × G)} {x y : ℝ} (hx : Recovers ρ x) (h : x ≤ y) :
    Recovers ρ y := by
  obtain ⟨V,hV,v⟩ := hx
  exact ⟨V,hV,v.trans h⟩

theorem turn_rate {a K : ℝ} (ha : 1 ≤ a) (hk : 0 ≤ K) (c s b : ℝ) :
    2*√(K*a*exp (-c*s/b)) ≤ 2*√K*a*exp (-(c/2)*s/b) := by
  have e : √a ≤ a := sqrt_le_iff.mpr (by constructor <;> nlinarith)
  have k : √(exp (-c*s/b)) = exp (-(c/2)*s/b) := by
    rw [show -c*s/b = -(c/2)*s/b + -(c/2)*s/b by ring,exp_add,←sq,sqrt_sq (exp_pos _).le]
  rw [sqrt_mul (by positivity),sqrt_mul hk,k,←mul_assoc,←mul_assoc]
  gcongr

end Recovery

open Recovery

theorem strip_recovery (D d R : ℕ) (hR : 1 ≤ R) (L : ℝ) (hL : 0 < L) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A G : Λ.Region) (l p : ℕ), Strip Λ A G l p → (l:ℝ)/b ≤ L*log (2+b) →
      A.Nonempty → G.Nonempty → ∀ dis : Disjoint A G,
      Recovers (ends Λ H.σ dis) (K*(1+p)*exp (-c*l/b)) := by
  by_cases hd : 1 ≤ d
  · obtain ⟨M,hM,f⟩ := strip_any D d R hR
    have a := zero_lt_two.trans_le (Canonical.factor_two D R hd M)
    have v := Canonical.exponent_pos D R hd hL
    refine ⟨2*√(Canonical.factor D d R M),Canonical.exponent D d R L/2,
      by positivity,by positivity,?_⟩
    intro b hb Λ H A G l p P hl ha hg dis
    have en : Canonical.EntropyBound Λ H.σ (M*b) := fun _ _ _ _ Q h => f _ hb _ H _ _ _ _ Q h
    apply Recovery.mono (from_kms (Canonical.strip_rate P hR hb hL hl H ha hg dis hM en))
    exact turn_rate (by simp) a.le _ _ _
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro _ _ Λ
    exact (hd Λ.size_pos).elim

theorem spatial_recovery (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A G : Λ.Region) (r : ℕ) (dis : Disjoint A G), Λ.Gap A G r →
      Recovers (ends Λ H.σ dis) (K*√(area Λ A G)*exp (-c*r/b)) := by
  obtain ⟨K,c,hK,hc,f⟩ := canonical_comparison D d R hR
  refine ⟨2*√K,c/2,by positivity,by positivity,?_⟩
  intro b hb Λ H A G r dis gap
  have a : (1:ℝ) ≤ area Λ A G := by exact_mod_cast area_pos dis gap
  apply Recovery.mono (from_kms ((f b hb _ H _ _ _ dis gap).trans (min_le_right _ _)))
  exact turn_rate (one_le_sqrt.mpr a) hK.le _ _ _

end ThermalSeparability
