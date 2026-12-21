import ThermalSeparability.Strip.Cuts

/-! The exact cost of the 3h interaction layers and the numerical
induction. The one-third in the recurrence leaves room for halving
the length, including odd lengths. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)


def penalty (D d R : ℕ) : ℝ := 12 * siteCost D d R * R

theorem penalty_nonneg : 0 ≤ penalty D d R := by unfold penalty siteCost;positivity

theorem recurrence {h : ℕ} (hm : 0 < h) (ha : 24*R*h ≤ l)
    (H : Λ.Local R b) (hb : 0 ≤ b) :
    3*P.decline H.σ l ≤ P.decline H.σ (l/2) + 2*(penalty D d R*b*p/h) := by
  obtain ⟨I,J,hi,hj,hk,hl,ho⟩ := select ha
  let w := 1/(2*(h:ℝ))
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hm
  have hp : 0 < (h:ℝ) := by positivity
  have hw : 0 < w := by unfold w;positivity
  have hw' : w ≤ 1/2 := by unfold w; gcongr;linarith
  have hI : I.length*w = 1/2 := by rw [hi]; unfold w; field_simp
  have hJ : J.length*w = 1 := by rw [hj,Nat.cast_mul,Nat.cast_ofNat];unfold w;field_simp
  have he := P.recursive_bound hk hl ho hw hw' hI hJ H hb (fun j e =>
    P.antitone _ ((Nat.le_add_right j R).trans (hl _ e)))
  have eq : 8*toll D d R p (I++J).length b*w^2 = penalty D d R*b*p/h := by
    rw [List.length_append,hi,hj]
    unfold w penalty toll
    push_cast
    field_simp
    ring
  rw [eq] at he
  linarith only [he]

theorem divisor {n : ℕ} (hR : 1 ≤ R) (hn : 48*R ≤ n) :
    let h := n/(24*R)
    2 ≤ h ∧ 24*R*h ≤ n ∧ 1+n ≤ 48*R*h := by
  let h := n/(24*R)
  have hp : 0 < 24*R := by omega
  have h₂ : 2 ≤ h := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hl := Nat.mul_div_le n (24*R)
  have hr : n < (h+1)*(24*R) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self h)
  have hu := Nat.mul_le_mul_left (24*R) (show h+1 ≤ 2*h by omega)
  rw [Nat.mul_comm (h+1)] at hr
  rw [← Nat.mul_assoc,show 24*R*2=48*R by ring] at hu
  exact ⟨h₂,hl,by change 1+n ≤ 48*R*h;omega⟩

theorem induction_bound {f : ℕ → ℝ} {M E K : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (h₁ : M * (48*R) ≤ K) (h₂ : 2*E*(48*R) ≤ K)
    (base : ∀ n ≤ l, f n ≤ M)
    (step : ∀ n ≤ l, ∀ h : ℕ, 0 < h → 24*R*h ≤ n → 3*f n ≤ f (n/2) + 2*(E / h)) :
    f l ≤ K/(1+l) := by
  have hK : 0 ≤ K := le_trans (by positivity) h₁
  suffices ∀ n ≤ l, f n ≤ K/(1+n) from this l le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro nl
    by_cases hs : 48*R ≤ n
    · let h := n/(24*R)
      obtain ⟨hh,he,ha⟩ := divisor hR hs
      have hp : 0 < h := lt_of_lt_of_le (by norm_num) hh
      have hn : 0 < n := by omega
      have hu := ih (n/2) (by omega) (by omega)
      have hf := step n nl h hp he
      have eq : (1:ℝ)+n ≤ 48*R*h := by exact_mod_cast ha
      have ht : (1:ℝ)+n ≤ 2*(1+↑(n/2:ℕ)) := by exact_mod_cast
        (show 1+n ≤ 2*(1+n/2) by omega)
      have lo : K/(1+↑(n/2:ℕ)) ≤ 2*(K/(1+n)) := by
        rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left ht hK]
      have hi : 2*(E/h) ≤ K/(1+n) := by
        rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left eq (by positivity : 0 ≤ 2*E)).trans
          (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right h₂ (by positivity))
      linarith only [hu,hf,lo,hi]
    have ht : (1:ℝ)+n ≤ 48*R := by exact_mod_cast (show 1+n ≤ 48*R by omega)
    exact (base n nl).trans ((le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left ht hM).trans h₁))

end ThermalSeparability.Strip
