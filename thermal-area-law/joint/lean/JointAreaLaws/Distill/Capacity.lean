import JointAreaLaws.Distill.Converse

/-! The operational rate is finite, and separable states have rate zero.
The converse uses a product decomposition of each single-copy vector. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs
open scoped ENNReal
variable {A B X O : Type} [Fintype A] [Fintype B] [Fintype X]
  [Fintype O] [DecidableEq O] [Nonempty O]

theorem LOCC.product {f : Vec A B → ℝ} (h : LOCC O f)
    (x : A → ℂ) (y : B → ℂ) :
    Fintype.card O * (mass (simple x y) - f (simple x y)) ≤ mass (simple x y) := by
  simpa using h.converse (fun _ : Unit => x) (fun _ => y)

theorem LOCC.dimension {f : Vec A B → ℝ} (h : LOCC O f) (v : Vec A B) :
    Fintype.card O * (mass v - f v) ≤ Fintype.card A * mass v := by
  classical
  let a : A → A → ℂ := fun i j => if j=i then 1 else 0
  let b : A → B → ℂ := fun i j => v (i,j)
  have he : ∑ i,simple (a i) (b i) = v := by
    funext z; simp [sum_apply,simple,a,b,ite_mul]
  have hm : ∑ i,mass (simple (a i) (b i)) = mass v := by
    conv_rhs => rw [mass,Fintype.sum_prod_type]
    apply sum_congr rfl;intro i _
    rw [simple_mass]
    simp [mass,a,b,apply_ite]
  have hh := h.converse a b
  rwa [he,hm] at hh

theorem rate_capacity (M : Mix A B X) {d : ℝ} (hd : 0 < d)
    (test : ∀ (n k : ℕ) (f : Vec (Fin n → A) (Fin n → B) → ℝ),
      LOCC (Str (Fin k)) f → ∀ i,(2:ℝ)^k * (1-f ((copies (Fin n) M).ket i)) ≤ d^n)
    {r : ℝ} (hr : Achieves M.mat r) : r ≤ log d := by
  by_contra! hx
  obtain ⟨N,hN⟩ := hr (1/2) (by norm_num)
  obtain ⟨T,hT⟩ := exists_nat_gt (log 2/(r-log d))
  let n := max T N
  have hn : log 2 < n*(r-log d) := (div_lt_iff₀ (sub_pos.mpr hx)).mp
    (hT.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
  obtain ⟨k,hk,f,hf,herr⟩ := hN n (le_max_right _ _)
  let C := copies (Fin n) M
  have he : risk C f ≤ 1/2 := herr C (copies_mat _)
  have hb := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (test n k f hf i) (C.pos i)
  change ∑ i,C.p i * ((2:ℝ)^k*(1-f (C.ket i))) ≤ ∑ i,C.p i*d^n at hb
  simp only [mul_left_comm (C.p _) ((2:ℝ)^k),← mul_sum,mul_sub,mul_one,sum_sub_distrib,
    ← sum_mul,C.total,one_mul] at hb
  have hpow : (2:ℝ)^k ≤ 2*d^n := by
    unfold risk at he
    linarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^k by positivity)]
  have hh := log_le_log (by positivity) hpow
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hh
  linarith

variable [DecidableEq A] [DecidableEq B]

/-- In particular, an infeasible target dimension cannot be achieved
by the choice of error functional or by an empty ensemble. -/
theorem ED_le [Nonempty A] (ρ : State (A × B)) :
    ED ρ ≤ ENNReal.ofReal (log (Fintype.card A)) := by
  refine iSup_le fun r => iSup_le fun hr => ENNReal.ofReal_le_ofReal ?_
  rw [← present_self ρ] at hr
  apply rate_capacity (present ρ (Equiv.refl _)) (by positivity) _ hr
  intro n k f hf i
  have hh := hf.dimension ((copies (Fin n) (present ρ (Equiv.refl _))).ket i)
  rw [Mix.norm,size_str,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_one] at hh
  push_cast at hh;exact hh

/-- Any finite convex combination of pure product states has no
distillable entanglement. -/
theorem ED_zero {ρ : State (A × B)} (M : Mix A B X) (he : ρ.mat=M.mat)
    (h : ∀ i,∃ x y,M.ket i = simple x y) : ED ρ = 0 := by
  choose a b hab using h
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => ?_) bot_le
  rw [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero]
  rw [he] at hr
  rw [← log_one]
  apply rate_capacity M (by norm_num) _ hr
  intro n k f hf i
  let x (u : Fin n → A) := ∏ l,a (i l) (u l)
  let y (v : Fin n → B) := ∏ l,b (i l) (v l)
  have hx : (copies (Fin n) M).ket i = simple x y := by
    funext z
    simp only [copies,bundle,simple,Function.comp_apply,hab,prod_mul_distrib,x,y]
  have hh := hf.product x y
  rw [← hx,Mix.norm,size_str,Fintype.card_fin] at hh
  push_cast at hh;rw [one_pow];exact hh

end JointAreaLaws.Distill
