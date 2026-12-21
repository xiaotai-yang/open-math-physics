import ThermalSeparability.Model

/-! A two-qubit check on the scope of the high-temperature claim.
Take a single bond with Hamiltonian J(I-2P), with P the Bell projector.
At b = βJ the probability of the Bell outcome exceeds one half exactly
when 2b exceeds log 3. -/
noncomputable section
namespace ThermalSeparability.Bell
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

abbrev Q := Fin 2
abbrev Pair := Q × Q

def P : Op Pair := Matrix.of fun i j =>
  if i.1=i.2 ∧ j.1=j.2 then 1/2 else 0

theorem herm : P.IsHermitian := by
  ext x y : 1
  change star (P y x) = P x y
  simp [P,and_comm,apply_ite star]

theorem square : P * P = P := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i=j <;> by_cases e : k=l <;>
    norm_num [P,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,h,e]

theorem unit_trace : P.trace = 1 := by
  norm_num [P,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]

def bond := (1:Op Pair) - (2:ℂ) • P

theorem bond_herm : bond.IsHermitian :=
  isHermitian_one.sub (herm.smul (show IsSelfAdjoint (2:ℂ) by simp [IsSelfAdjoint]))

theorem bond_acts : bond * P = -P := by
  rw [bond,Matrix.sub_mul,Matrix.smul_mul,one_mul,square,two_smul];abel

theorem bond_complement : bond * (1-P) = 1-P := by
  rw [Matrix.mul_sub,mul_one,bond_acts,bond,two_smul];abel

theorem unit : bond ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,bond_herm.eq]
  conv_lhs => rhs;unfold bond
  rw [Matrix.mul_sub,mul_one,Matrix.mul_smul,bond_acts,smul_neg,bond]
  abel

theorem bond_norm : ‖bond‖ = 1 := opNorm_unitary unit

theorem spectral_exp {X : Type} [Fintype X] [DecidableEq X] {H M : Op X} {t : ℝ}
    (e : H*M = (t:ℂ) • M) :
    NormedSpace.exp H * M = (exp t : ℂ) • M := by
  have p (n : ℕ) : H^n*M = ((t:ℂ)^n) • M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Matrix.mul_assoc,e,Matrix.mul_smul,ih,smul_smul,pow_succ']
  rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) H).mul_right M).unique
  simpa only [Matrix.smul_mul,p,smul_smul,smul_eq_mul] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (t:ℂ)).smul_const M

def energy (b : ℝ) := Energy.ofHermitian ((b:ℂ) • bond)
  (bond_herm.smul (show IsSelfAdjoint (b:ℂ) by simp [IsSelfAdjoint]))

theorem exponential (b : ℝ) :
    NormedSpace.exp (-(energy b).mat) =
      (exp b:ℂ) • P + (exp (-b):ℂ) • ((1:Op Pair)-P) := by
  have h : -((energy b).mat)*P = (b:ℂ) • P := by
    rw [energy,Energy.ofHermitian_mat,Matrix.neg_mul,Matrix.smul_mul,bond_acts,smul_neg]
    exact neg_neg _
  have k : -((energy b).mat)*(1-P) = ((-b:ℝ):ℂ) • (1-P) := by
    rw [energy,Energy.ofHermitian_mat,Matrix.neg_mul,Matrix.smul_mul,bond_complement,
      Complex.ofReal_neg,neg_smul]
  rw [←spectral_exp h,←spectral_exp k,←Matrix.mul_add,add_sub_cancel,mul_one]

theorem partition (b : ℝ) : (energy b).Z = exp b+3*exp (-b) := by
  have k := (energy b).partition_mat
  rw [Gibbs.partition,exponential,trace_add,trace_smul,trace_smul,trace_sub,unit_trace,
    trace_one,Fintype.card_prod,Fintype.card_fin] at k
  apply Complex.ofReal_injective
  rw [←k]
  push_cast
  simp only [smul_eq_mul]
  ring



theorem probability (b : ℝ) :
    ((energy b).gibbs.mean P).re = exp (2*b)/(exp (2*b)+3) := by
  have z : (energy b).Z * ((energy b).gibbs.mean P).re = exp b := by
    rw [←Complex.re_ofReal_mul,State.mean,←smul_eq_mul,←trace_smul,←Matrix.smul_mul,
      Energy.boltzmann,exponential,Matrix.add_mul,Matrix.smul_mul,square,
      Matrix.smul_mul,Matrix.sub_mul,one_mul,square,sub_self,smul_zero,add_zero,
      trace_smul,unit_trace,smul_eq_mul,mul_one,Complex.ofReal_re]
  rw [eq_div_iff (by positivity)]
  have k := congrArg (fun x : ℝ => x*exp b) z
  rw [partition] at k
  rw [two_mul,exp_add]
  have v : exp (-b)*exp b = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  dsimp only at k
  linear_combination k - 3*((energy b).gibbs.mean P).re*v

theorem overlap (α β : State Q) : ((α.prod β).mean P).re ≤ 1/2 := by
  have e : (α.prod β).mean P = (α.mean β.matᵀ)/2 := by
    simp [State.mean,State.prod_mat,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      kroneckerMap_apply,P,transpose_apply,mul_ite,ite_and,div_eq_mul_inv,add_mul]
  rw [e,Complex.div_ofNat_re]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (mean_le_trace α β.psd.transpose).trans_eq (by rw [trace_transpose,State.trace_mat];rfl)

theorem mixture {X : Op Pair} (h : Separable X) : evaluation P X ≤ 1/2 := by
  let s := {X | evaluation P X ≤ 1/2}
  have cv : Convex ℝ s := (convex_Iic _).linear_preimage (evaluation P)
  refine convexHull_min ?_ cv h
  rintro _ ⟨α,β,rfl⟩
  exact (eval_mean P _).trans_le (overlap α β)

theorem entangled {b : ℝ} (h : log 3 < 2*b) : ¬ Separable (energy b).gibbs.mat := by
  intro e
  have k := mixture e
  rw [eval_mean,probability,div_le_iff₀ (by positivity)] at k
  linarith [(log_lt_iff_lt_exp (by norm_num : (0:ℝ)<3)).mp h]



theorem lower (b : ℝ) :
    2*(exp (2*b)/(exp (2*b)+3))-1 ≤ sepDistance (energy b).gibbs := by
  let ρ := (energy b).gibbs
  obtain ⟨γ,s,_,_,a⟩ := (distance_iff (ρ:=ρ)).mp (le_refl _)
  have k := (abs_le.mp ((tr_pair_le _ bond_norm.le).trans a)).1
  have score (τ : State Pair) : evaluation bond τ.mat = 1-2*(τ.mean P).re := by
    rw [eval_mean,bond,State.mean_diff,State.mean_one,State.mean_smul,
      Complex.sub_re,Complex.one_re]
    simp
  rw [map_sub,score,score] at k
  have u := mixture s
  rw [eval_mean] at u
  change 2*(exp (2*b)/(exp (2*b)+3))-1 ≤ sepDistance ρ
  rw [←probability]
  change 2*(ρ.mean P).re-1 ≤ sepDistance ρ
  linarith

theorem at_one : ¬ Separable (energy 1).gibbs.mat := by
  apply entangled
  rw [mul_one,log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)]

end ThermalSeparability.Bell
