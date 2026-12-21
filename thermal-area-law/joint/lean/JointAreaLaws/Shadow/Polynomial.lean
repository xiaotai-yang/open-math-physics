import JointAreaLaws.Shadow.Powers
import JointAreaLaws.Sampling.Basis

/-! A coefficient recurrence for the integer-grid Lagrange polynomials. Intermediate coefficients are bounded without a search over subsets. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Polynomial
def prefixPol (i n : ℕ) : ℂ[X] :=
  ∏ j ∈ (range n).erase i, Lagrange.basisDivisor (i:ℂ) j

theorem prefix_start (i : ℕ) : prefixPol i 0 = 1 := by simp [prefixPol]

theorem prefix_step (i n j : ℕ) : (prefixPol i (n+1)).coeff j =
    if n = i then (prefixPol i n).coeff j else
    ((i:ℂ)-n)⁻¹ * ((if j = 0 then 0 else (prefixPol i n).coeff (j-1)) -
      n * (prefixPol i n).coeff j) := by
  by_cases h : n = i
  · subst i;simp [prefixPol,range_add_one]
  have he : prefixPol i (n+1) = Lagrange.basisDivisor (i:ℂ) n * prefixPol i n := by
    unfold prefixPol
    rw [range_add_one,erase_insert_of_ne h,prod_insert (by simp)]
  rw [he,if_neg h,Lagrange.basisDivisor,mul_assoc,sub_mul,coeff_C_mul,coeff_sub,coeff_C_mul]
  cases j <;> simp

theorem spacing {n i : ℕ} (h : n ≠ i) : 1 ≤ ‖(i:ℂ)-n‖ := by
  rw [Sampling.grid_distance];exact_mod_cast (show 1 ≤ Nat.dist i n from Nat.dist_pos_of_ne h.symm)

theorem prefix_size {n m : ℕ} (i j : ℕ) (h : n ≤ m) :
    ‖(prefixPol i n).coeff j‖ ≤ (1+(m:ℝ))^n := by
  induction n generalizing j with
  | zero => cases j <;> simp [prefix_start,coeff_one]
  | succ n ih =>
    have hb := ih j (by omega)
    rw [prefix_step]
    split
    · exact hb.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))
    rename_i hn
    rw [norm_mul,norm_inv,pow_succ']
    apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (spacing hn))).trans
    rw [add_mul,one_mul]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · split
      · rw [norm_zero];positivity
      exact ih _ (by omega)
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast (show n ≤ m by omega)) hb (norm_nonneg _) (by positivity)

variable {I : Type} {G : Gauge I} {n i j : I → ℕ}

theorem separated (hi : Calc G.C i) (hn : Calc G.C n)
    (hs : Small G.w i) (ht : Small G.w n) (h : ∀ l,n l ≠ i l) :
    Near G fun l => ((i l:ℂ)-n l)⁻¹ := by
  apply ((Near.nat hi hs).sub (Near.nat hn ht)).inv
  · intro l;exact norm_pos_iff.mp (zero_lt_one.trans_le (spacing (h l)))
  exact (Moderate.const _ 1).mono fun l => (norm_inv _).trans_le
    (inv_le_one_of_one_le₀ (spacing (h l)))

theorem prefix_coeff (hn : Calc G.C n) (hs : Small G.w n)
    (hi : Calc G.C i) (ht : Small G.w i) :
    Values (Shape.interval (G := G) hn hs) (fun l j => (prefixPol (i l) (n l)).coeff j) := by
  let F (l : I) (k : ℕ) (j : Fin (n l)) := (prefixPol (i l) k).coeff j
  let B l := 1+(n l:ℝ)
  have hh : Moderate G.w B := (Moderate.const _ 1).add (Moderate.nat hs)
  apply Values.repeat _ hn hs F (hh.pow (by intro;unfold B;positivity) hs)
  · intro l k hk j
    exact (prefix_size _ _ hk).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk)
  · apply Values.intro
    intro J D f j he hj
    have hc : Calc D (fun k => (j k).val) := hj
    exact (Near.ite (hc.eq (Calc.const _ 0)) (Near.one _) (Near.zero _)).congr
      fun _ => by simp [F,prefix_start,coeff_one]
  intro J D f k p he hp hl U hk hc hF
  have hn' := he.lift hi
  have hu : Small (G.lift he).w k := (hs.reindex f).mono (fun l => (hk l).le)
  apply Values.intro
  intro K E g z hg hz
  let H := (G.lift he).atBits hp ((he.small G.digits).mono hl)
  let V := H.lift hg
  have hk' := hg.lift hc
  have hi' := hg.lift hn'
  have ha : Calc E (fun r => (z r).val) := hz
  have hb := hF.visit hg hz
  apply Near.cases (hk'.eq hi')
  · apply (hb.cut _).congr
    intro l
    unfold F;rw [prefix_step,if_pos (of_decide_eq_true l.property)]
  let b r := decide (k (g r) = i (f (g r))) ≠ true
  let y (r : K) : Fin (n (f (g r))) := ⟨(z r).val-1,by have := (z r).isLt;omega⟩
  have hv := hF.visit hg (x := y) ha.pred
  have hh := (Near.ite (ha.eq (Calc.const _ 0)) (Near.zero V) hv).sub
    ((Near.nat hk' (hu.reindex g)).mul hb)
  have hd (r : Subtype b) : k (g r.val) ≠ i (f (g r.val)) := fun e => r.property (decide_eq_true e)
  have he' := separated (G := V.cut b) (hi'.restrict b) (hk'.restrict b)
    (((ht.reindex f).reindex g).reindex Subtype.val) ((hu.reindex g).reindex Subtype.val) hd
  apply (he'.mul (hh.cut b)).congr
  intro r
  simp only [F,prefix_step,if_neg (hd r),decide_eq_true_eq,y]


end JointAreaLaws.Shadow
