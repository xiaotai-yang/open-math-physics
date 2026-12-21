import ThermalSeparability.Bridge.Halves

/-! A uniform choice of the observation time and the exponential
error. All constants here precede the box, temperature and strip. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)

open Locality Strip
variable {c K U T B : ℝ} {m : ℕ}

def scale (D d R : ℕ) (c : ℝ) := 1024*R*(1+speed D d R)+128/c

theorem scale_pos (D : ℕ) (hd : 1 ≤ d) (hc : 0 < c) : 0 < scale D d R c := by
  have := speed_pos D R hd
  unfold scale;positivity

theorem timing (hR : 1 ≤ R) (hd : 1 ≤ d) (hb : 1 ≤ b) (hc : 0 < c)
    (ht : 1 ≤ T) (e : scale D d R c*b*T = l) (hm : m = l/8) :
    64*R ≤ m ∧ 8*b ≤ m ∧ speed D d R*b*(T+1) ≤ (m:ℝ)/R ∧
    exp (-((m:ℝ)/R/2)) ≤ exp (-T)^4 ∧ 8*b*T ≤ c*m := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have a := speed_pos D R hd
  have t : 0 < T := by linarith
  have v : 0 < b := by linarith
  have u : (1:ℝ) ≤ R*b*T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hR' hb) ht
  have x : 1024*R*(1+speed D d R)*b*T ≤ l := by
    rw [←e]
    unfold scale
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have z : 1024*R*b*T ≤ l := by
    linarith only [x,show 0 ≤ (R:ℝ)*speed D d R*b*T by positivity]
  have y : 16 ≤ l := by
    have hl : (16:ℝ) ≤ l := by linarith only [u,z]
    exact_mod_cast hl
  have w : (l:ℝ) ≤ 16*m := by exact_mod_cast (by omega : l ≤ 16*m)
  have s : 64*R*b*T ≤ m := by linarith only [w,z]
  have w₁ : (R:ℝ) ≤ R*b*T :=
    (le_mul_of_one_le_right (Nat.cast_nonneg R) hb).trans
      (le_mul_of_one_le_right (by positivity) ht)
  have w₂ : b ≤ R*b*T := (le_mul_of_one_le_left v.le hR').trans
    (le_mul_of_one_le_right (by positivity) ht)
  refine ⟨?_,by linarith only [s,w₂,v],?_,?_,?_⟩
  · have g : 64*(R:ℝ) ≤ m := by linarith only [s,w₁]
    exact_mod_cast g
  · rw [le_div_iff₀ (by positivity)]
    linarith only [x,w,show 0 ≤ (R:ℝ)*b*T by positivity,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (R:ℝ)*speed D d R*b)]
  · rw [←exp_nat_mul,exp_le_exp]
    norm_num
    have hv : 8*T ≤ (m:ℝ)/R := (le_div_iff₀ (by positivity)).mpr (by
      linarith only [s,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (R:ℝ)*T),
        show 0 ≤ (R:ℝ)*T by positivity])
    linarith
  · have v : 128/c*b*T ≤ l := by
      rw [←e];unfold scale
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have k := v.trans w
    field_simp at k
    linarith only [k]



def Decay (ρ : State Λ.Config) (b U c : ℝ) :=
  ∀ (A G : Λ.Region) (r : ℕ) (dis : Disjoint A G), Λ.Gap A G r →
    kms (ends Λ ρ dis) ≤ U*√(area Λ A G)*exp (-c*r/b)

theorem reset_decay {ρ : State Λ.Config} (h : Decay ρ b U c) (hc : 0 < c) (hU : 0 < U)
    (hb : 1 ≤ b) (ht : 8*b*T ≤ c*m) (hB : 2 ≤ B) (he : 2*U*3^D*p ≤ B) :
    Ready ρ m p (allowance (exp (-T)) B) := by
  intro Z A r dis gap hr hw
  have h₀ : 0 < b := by linarith
  have ha : (1:ℝ) ≤ area Λ Z A := by exact_mod_cast (area_pos dis gap)
  have ha' : (area Λ Z A:ℝ) ≤ p*(3:ℝ)^D := by
    exact_mod_cast ((min_le_left _ _).trans ((inner_le_edges Λ Z).trans hw))
  have e : U*√(area Λ Z A) ≤ (B/2)^2 := by
    have t := (sqrt_le_iff.mpr (show 0 ≤ (area Λ Z A:ℝ) ∧ (area Λ Z A:ℝ) ≤
      (area Λ Z A:ℝ)^2 by constructor <;> nlinarith)).trans ha'
    nlinarith only [hB,he,mul_le_mul_of_nonneg_left t hU.le]
  have a : exp (-c*r/b) ≤ (exp (-T)^4)^2 := by
    rw [←exp_nat_mul,←exp_nat_mul,exp_le_exp,div_le_iff₀ h₀]
    have hr' : (m:ℝ) ≤ r := by exact_mod_cast hr
    norm_num
    linarith only [ht,mul_le_mul_of_nonneg_left hr' hc.le]
  apply sqrt_le_iff.mpr
  refine ⟨by unfold allowance;positivity,(h _ _ _ dis gap).trans ?_⟩
  apply (mul_le_mul e a (exp_pos _).le (sq_nonneg _)).trans_eq
  unfold allowance;ring

def budget (D d R : ℕ) (K U : ℝ) :=
  2 + 2*U*3^D + 2*K + Analysis.loss*K + 16*(128*R^2*siteCost D d R) + 2*reach D R

theorem prices (D d R p : ℕ) (hK : 0 < K) (hU : 0 < U) :
    let B := budget D d R K U*(1+p)
    2 ≤ B ∧ 2*U*3^D*p ≤ B ∧ 2*K*p ≤ B ∧ Analysis.loss*(K*p) ≤ B ∧
      16*(128*R^2*siteCost D d R*p) ≤ B ∧ 2*reach D R*p ≤ B := by
  have h₁ : 0 ≤ 2*U*3^D := by positivity
  have h₂ : 0 ≤ Analysis.loss*K := mul_nonneg Analysis.loss_pos.le hK.le
  have h₃ : 0 ≤ (128*(R:ℝ)^2*siteCost D d R) := by unfold siteCost;positivity
  have h₄ := reach_pos D R
  have h := Nat.cast_nonneg (α:=ℝ) p
  dsimp only [budget]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hK,h₁,h₂,h₃,h₄,h,
    mul_nonneg hK.le h,mul_nonneg h₁ h,mul_nonneg h₂ h,mul_nonneg h₃ h,mul_nonneg h₄.le h]

theorem zone {H : Λ.Local R b} (hR : 1 ≤ R) (hb : 1 ≤ b) (hc : 0 < c)
    (hK : 0 < K) (hU : 0 < U) (he : Canonical.EntropyBound Λ H.σ (K*b))
    (hy : Decay H.σ b U c) (ht : 1 ≤ T) (e : scale D d R c*b*T = l) :
    Zone H (l/8) p (exp (-T)) (budget D d R K U*(1+p)) T K := by
  obtain ⟨a,x,u,v,w⟩ := timing hR Λ.size_pos hb hc ht e rfl
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := prices D d R p hK hU
  refine ⟨hR,hb,a,x,he,hK.le,reset_decay hy hc hU hb w a₁ a₂,by linarith,a₃,a₄,a₅,
    exp_pos _,exp_le_one_iff.mpr (by linarith),ht,le_rfl,u,?_⟩
  unfold allowance
  have k := mul_le_mul_of_nonneg_left v (mul_nonneg (reach_pos D R).le (Nat.cast_nonneg p))
  linarith only [k,mul_le_mul_of_nonneg_right a₆ (by positivity : 0 ≤ exp (-T)^4)]

end ThermalSeparability.Bridge
