import Gibbs.Open3.Signed

/-! # Passing from conditional estimates to the full covariance -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U V : Finset α}
  {X Y : α → Prop} {w v : Finset α → ℝ}
  {a b c d l r i j : Finset α → ℂ} {z p m : α → ℝ}
namespace Signed
variable {K t x y e : ℝ} {A B C : ℂ}

def Close (S : Finset α) (w : Finset α → ℝ) (a b : Finset α → ℂ) (x : ℝ) :=
  ∀ U ⊆ S, w U ≠ 0 → ‖a U - b U‖ ≤ x

/-- Exact evaluation after summing the optional labels. -/
def Evaluates (S : Finset α) (w : Finset α → ℝ) (a : Finset α → ℂ) (A : ℂ) :=
  Z (observable w a) S = A * ((Z w S : ℝ) : ℂ)

omit [DecidableEq α] in
lemma Close.trans (h : Close S w a b x) (k : Close S w b c y) : Close S w a c (x+y) :=
  fun _ i j => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h _ i j) (k _ i j))

omit [DecidableEq α] in
lemma Close.mul (h : Close S w a c x) (k : Close S w b d y)
    (u : Bounded S a) (v : Bounded S d) :
    Close S w (fun U => a U * b U) (fun U => c U * d U) (x+y) := by
  intro U i j
  rw [show a U * b U - c U * d U = (a U - c U) * d U + a U * (b U - d U) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (v _ i)).trans (h _ i j))
    ((mul_le_of_le_one_left (norm_nonneg _) (u _ i)).trans (k _ i j))

omit [DecidableEq α] in
lemma Close.sum (h : Close S w a b x) (z : 0 ≤ x) (q : Z (magnitude w) S ≤ K) :
    ‖Z (observable w a) S - Z (observable w b) S‖ ≤ x * K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left q z)
  rw [Z,Z,Z,← sum_sub_distrib,mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun U i => ?_
  rw [observable,observable,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,magnitude]
  by_cases u : w U = 0
  · simp [u]
  exact mul_le_mul_of_nonneg_right (h U (mem_powerset.mp i) u) (abs_nonneg _)

omit [DecidableEq α] in
lemma Bounded.sum (h : Bounded S a) (q : Z (magnitude w) S ≤ K) :
    ‖Z (observable w a) S‖ ≤ K :=
  (norm_sum_le ..).trans ((sum_le_sum (fun _ i => h.dom w _ (mem_powerset.mp i))).trans q)

omit [DecidableEq α] in
lemma denominator (q : Z (magnitude w) S ≤ K) : ‖((Z w S : ℝ) : ℂ)‖ ≤ K := by
  rw [Complex.norm_real]
  exact (norm_sum_le ..).trans q

omit [DecidableEq α] in
lemma small_product {a b c d : ℂ} (u : ‖a-c‖ ≤ x*K) (v : ‖b-d‖ ≤ y*K)
    (r : ‖a‖ ≤ K) (s : ‖d‖ ≤ K) :
    ‖a*b-c*d‖ ≤ (x+y)*K^2 := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have l := (norm_nonneg _).trans r
  exact (add_le_add (mul_le_mul u s (norm_nonneg _) ((norm_nonneg _).trans u))
    (mul_le_mul r v (norm_nonneg _) l)).trans_eq (by ring)

theorem approximate (f : Factors G S w) (h : Depends S X c) (k : Depends S Y d)
    (u : Bounded S a) (r : Bounded S c) (s : Bounded S d)
    (a' : Close S w a c x) (b' : Close S w b d y)
    (l' : Close S w l (fun U => a U * b U) e)
    (p : Span G S m X Y t) (g : ∀ x ∈ S, 0 ≤ m x) (q : Z (tilted m w) S ≤ K)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (ne : 0 ≤ e)
    (z : 1 ≤ Z w S) (i : Evaluates S w a A) (j : Evaluates S w b B)
    (o : Evaluates S w l C) :
    ‖C-A*B‖ ≤ (e+2*(x+y)+2*Real.exp (-t))*K^2 := by
  have D := (magnitude_bound g w).trans q
  have W := denominator D
  have L := l'.trans (a'.mul b' u s)
  have T := L.sum (add_nonneg ne (add_nonneg nx ny)) D
  have H := small_product (a'.sum nx D) (b'.sum ny D) (u.sum D) (s.sum D)
  have M := correlation f h k r s p g q
  let Z' := ((Z w S : ℝ) : ℂ)
  let F := Z (observable w (fun U => c U * d U)) S
  have k' : ‖(Z (observable w l) S - F) * Z'‖ ≤ (e+(x+y))*K^2 := by
    rw [norm_mul]
    exact (mul_le_mul T W (norm_nonneg _) ((norm_nonneg _).trans T)).trans_eq (by ring)
  have m' : ‖Z (observable w l) S * Z' - Z (observable w a) S * Z (observable w b) S‖ ≤
      (e+2*(x+y)+2*Real.exp (-t))*K^2 := by
    have h' := norm_sub_le_norm_sub_add_norm_sub (Z (observable w l) S * Z') (F*Z')
      (Z (observable w a) S * Z (observable w b) S)
    rw [← sub_mul] at h'
    apply h'.trans
    have g' := (norm_sub_le_norm_sub_add_norm_sub (F*Z')
      (Z (observable w c) S * Z (observable w d) S)
      (Z (observable w a) S * Z (observable w b) S)).trans
        (add_le_add M ((norm_sub_rev ..).le.trans H))
    exact (add_le_add k' g').trans_eq (by ring)
  unfold Evaluates at i j o
  unfold Z' at m'
  rw [o,i,j,show ∀ r : ℂ, C*r*r - A*r*(B*r) = (C-A*B)*r^2 by intro;ring,
    norm_mul,norm_pow,Complex.norm_of_nonneg (zero_le_one.trans z)] at m'
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ z)).trans m'

end Signed
end Gibbs.Open3
