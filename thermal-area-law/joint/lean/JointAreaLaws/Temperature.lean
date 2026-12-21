import JointAreaLaws.ProjectiveLimit
import JointAreaLaws.Smoothing

/-! Linear cost with zero slabs. Balancing the two terms in the slab
estimate gives the square-root cost without a logarithmic loss. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs Real Finset

variable {D d R : ℕ} {Λ : Box D d} {b x : ℝ}

def linearCost (D d R : ℕ) : ℝ := 2 * siteCost D d R * (2*R+1:ℕ)^D
def rootCost (D d R : ℕ) : ℝ := 16 + 4 * geometryCost D R * (log d + siteCost D d R)

theorem size_pos (Λ : Box D d) : 1 ≤ d := Nat.le_trans (Nat.succ_pos _) (Λ.bound (fun _ => 0))

theorem linearCost_nonneg (D d R : ℕ) : 0 ≤ linearCost D d R := by
  unfold linearCost siteCost
  positivity

theorem rootCost_pos (hd : 1 ≤ d) (D R : ℕ) : 0 < rootCost D d R := by
  have h := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  unfold rootCost geometryCost siteCost
  positivity

def rawCut (A : Λ.Region) : Λ.Zones 0 := ⟨fun i => if i ∈ A then 0 else 1, by
  intro i; dsimp only; split <;> omega⟩

theorem rawCut_L (A : Λ.Region) : (Λ.rawCut A).L = A := by
  ext i
  simp [Zones.L,rawCut]

theorem rawCut_R (A : Λ.Region) : (Λ.rawCut A).R = Aᶜ := by
  ext i
  simp [Zones.R,rawCut]

theorem Local.linear_thermal (H : Λ.Local R b) (A : Λ.Region) (hb : 0 < b)
    (hx : 0 < x) (hx' : x ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    Cheap (1/x) (Λ.across A (H.power x))
      (exp (linearCost D d R * Λ.boundary A * (b*x)) + δ) := by
  let P := Λ.rawCut A
  have hl : P.Locality R := fun i j _ => (P.upper i).trans (by omega)
  have hc := P.layer_cost H Λ.size_pos hb.le hl (Λ.collar A R) (by
    intro Z h hl hr
    rw [show P.L = A from rawCut_L A] at hl
    rw [show P.R = Aᶜ from rawCut_R A] at hr
    exact Λ.crossing_hits_collar h hl hr)
  have hm : P.mistakes A = 0 := by simp [Zones.mistakes,P,rawCut_L,rawCut_R]
  have ht := P.bad_card A
  rw [hm,pow_zero] at ht
  have he : Fintype.card (P.Bad A) = 1 := Nat.le_antisymm ht Fintype.card_pos
  have he' : 2 * (siteCost D d R * ((Λ.collar A R).card*b)) * x ≤
      linearCost D d R * Λ.boundary A * (b*x) := by
    have ha : ((Λ.collar A R).card:ℝ) ≤ (Λ.boundary A:ℝ) * ((2*R+1:ℕ)^D:ℕ) := by
      exact_mod_cast Λ.collar_card A R
    unfold linearCost
    have hs : 0 ≤ siteCost D d R := by unfold siteCost; positivity
    calc
      _ ≤ 2 * (siteCost D d R * ((Λ.boundary A * ((2*R+1:ℕ)^D:ℕ):ℝ)*b)) * x := by
        push_cast at ha ⊢
        gcongr
      _ = _ := by push_cast; ring
  have hf (a d' : Layer P.slabs) := hc.linear hx hx' a d' δ hδ
  simp only [Energy.relabel_gibbs,State.relabel_eval] at hf
  have heq := P.restore A _ hx hx' hf
  rw [he,Nat.cast_one,one_pow,one_mul] at heq
  exact heq.mono (add_le_add (exp_le_exp.mpr he') le_rfl)

theorem balance_cost {a t g C : ℝ} {u m : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hg : 0 ≤ g) (hc : 0 ≤ C) (hm : (m:ℝ) ≤ g*u*a)
    (hu : u = ⌈√t⌉₊) (hbx : b*x = t) :
    ((d:ℝ)^m)^2 * (16 * exp (4*(C*((m:ℝ)*b))*x/u/u)) ≤
      exp ((16 + 4*g*(log d + C))*a*√t) := by
  have hp : 0 < t := by linarith
  have h₁ : 1 ≤ √t := one_le_sqrt.mpr ht
  have h₂ : √t ≤ (u:ℝ) := by rw [hu]; exact Nat.le_ceil _
  have h₃ : (u:ℝ) ≤ 2*√t := by
    rw [hu]; linarith [Nat.ceil_lt_add_one (sqrt_nonneg t)]
  have up : 0 < (u:ℝ) := by linarith
  have ap : 0 ≤ a := by linarith
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hl := log_nonneg dp
  have hu' : t/u ≤ √t := by
    rw [div_le_iff₀ up]
    nlinarith [sq_sqrt hp.le, mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg t)]
  have h₄ : 4*(C*((m:ℝ)*b))*x/u/u ≤ 4*g*C*a*√t := by
    calc
      _ = 4*C*m*t/u/u := by rw [← hbx]; ring
      _ ≤ 4*C*(g*u*a)*t/u/u := by gcongr
      _ = 4*g*C*a*(t/u) := by field_simp
      _ ≤ _ := by gcongr
  have h₅ : (m:ℝ)*log d ≤ g*(2*√t)*a*log d := by
    apply (mul_le_mul_of_nonneg_right hm hl).trans
    gcongr
  have h₆ : 16 ≤ 16*a*√t := by nlinarith [one_le_mul_of_one_le_of_one_le ha h₁]
  have hl' : (16:ℝ) ≤ exp 16 := by linarith [add_one_le_exp 16]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' (exp_pos _).le)
    (sq_nonneg ((d:ℝ)^m))).trans
  have e : (d:ℝ)^m = exp (m*log d) := by rw [exp_nat_mul,exp_log hd']
  rw [e,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem Local.sqrt_thermal (H : Λ.Local R b) (A : Λ.Region) (hr : 1 ≤ R)
    (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 1/2) (ht : 1 ≤ b*x) (ha : 1 ≤ Λ.boundary A) :
    Cheap (1/x) (Λ.across A (H.power x))
      (exp (rootCost D d R * Λ.boundary A * √(b*x))) := by
  let u := ⌈√(b*x)⌉₊
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨P,hl,hm⟩ := Λ.smooth_zones A hu hr
  have hc := P.layer_cost H Λ.size_pos hb.le hl (P.errors A)
    (P.touches A (by positivity) hl)
  rw [P.errors_card] at hc
  apply (P.physical_cost A hu rfl H.E hc hx hx').mono
  exact balance_cost Λ.size_pos (by exact_mod_cast ha) ht
    (by unfold geometryCost; positivity) (by unfold siteCost; positivity) hm rfl rfl

end JointAreaLaws.Box
