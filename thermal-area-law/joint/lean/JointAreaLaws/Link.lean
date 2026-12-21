import JointAreaLaws.NetworkBound

/-! A single interaction across one link. Its coefficient is split into
two pieces with equal absolute values before applying the network bound. -/
noncomputable section
namespace JointAreaLaws.Net
open Matrix Gibbs CkgGap Real Finset
open scoped Matrix.Norms.L2Operator

variable {ι κ α : Type} {k : ℕ} {W : Fin k → Type}

def firstPart (z : ℂ) : ℂ := √‖z‖
def secondPart (z : ℂ) : ℂ := z / firstPart z

theorem parts_mul (z : ℂ) : firstPart z * secondPart z = z := by
  by_cases hz : z = 0
  · simp [hz,firstPart,secondPart]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sqrt_ne_zero'.mpr (norm_pos_iff.mpr hz)))

@[simp] theorem norm_first (z : ℂ) : ‖firstPart z‖ = √‖z‖ := by
  rw [firstPart,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]

@[simp] theorem norm_second (z : ℂ) : ‖secondPart z‖ = √‖z‖ := by
  rw [secondPart,norm_div,norm_first]
  by_cases h : z = 0
  · simp [h]
  · exact (div_eq_iff (by positivity : √‖z‖ ≠ 0)).mpr (mul_self_sqrt (norm_nonneg _)).symm

variable (P : Net ι κ W α) (v : Fin (k+1) → α → ℂ)

def scaleBonds : Net ι κ W α where
  left s := firstPart (v 0 s) • P.left s
  right s := secondPart (v (Fin.last k) s) • P.right s
  mid i s t := (secondPart (v i.castSucc s) * firstPart (v i.succ t)) • P.mid i s t

theorem bond_scalar (f g : Fin (k+1) → ℂ) :
    f 0 * g (Fin.last k) * (∏ i : Fin k, g i.castSucc * f i.succ) = ∏ i, f i * g i := by
  rw [prod_mul_distrib,prod_mul_distrib (f := f),Fin.prod_univ_succ f,Fin.prod_univ_castSucc g]
  ring

theorem term_scaled (s : Fin (k+1) → α) :
    (P.scaleBonds v).term s = (∏ i, v i (s i)) • P.term s := by
  ext a b
  simp only [term,scaleBonds,word,of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
  have he := bond_scalar (fun i => firstPart (v i (s i))) (fun i => secondPart (v i (s i)))
  simp only [parts_mul, prod_mul_distrib] at he
  rw [← he]
  ring

variable [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)]
  [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (W i)]

theorem control_scaled (hl : ∀ s, opNorm (P.left s) ≤ 1) (hr : ∀ s, opNorm (P.right s) ≤ 1)
    (hm : ∀ i s t, opNorm (P.mid i s t) ≤ 1) :
    (P.scaleBonds v).Control 0 1 1 (fun i s => √‖v i s‖) := by
  constructor
  · exact fun i s => sqrt_nonneg _
  · intro s
    rw [sx_zero,scaleBonds,opNorm_smul,norm_first,one_mul]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (hl _)
  · intro s
    rw [sx_zero,scaleBonds,opNorm_smul,norm_second,one_mul]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (hr _)
  · intro i s t
    rw [scaleBonds,opNorm_smul,norm_mul,norm_first,norm_second]
    exact mul_le_of_le_one_right (by positivity) (hm _ _ _)

def choiceAt (j : Fin (k+1)) : Fin (k+1) → Bool := fun i => decide (i = j)

def linkCoeff (j : Fin (k+1)) (z : ℂ) (i : Fin (k+1)) (b : Bool) : ℂ :=
  if b then (if i = j then z else 0) else 1

theorem link_weight (j : Fin (k+1)) (z : ℂ) :
    weightCost (fun i s => √‖linkCoeff j z i s‖) = 1 + ‖z‖ := by
  rw [weightCost,prod_eq_single j]
  · simp [linkCoeff,sq_sqrt,add_comm]
  · intro i _ hij; simp [linkCoeff,hij]
  · simp

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] in
theorem link_eval (Q : Net ι κ W Bool) (j : Fin (k+1)) (z : ℂ) :
    (Q.scaleBonds (linkCoeff j z)).eval =
      Q.term (fun _ => false) + z • Q.term (choiceAt j) := by
  let o := fun _ : Fin (k+1) => false
  let e := choiceAt j
  have eo : e ≠ o := by
    intro h
    have := congrFun h j
    simp [e,o,choiceAt] at this
  have he : (∏ i,linkCoeff j z i (e i)) = z := by
    rw [prod_eq_single j]
    · simp [linkCoeff,e,choiceAt]
    · intro i _ hij; simp [linkCoeff,e,choiceAt,hij]
    · simp
  rw [eval, ← sum_subset (subset_univ ({e,o} : Finset (Fin (k+1) → Bool)))]
  · rw [sum_pair eo,term_scaled,term_scaled,he]
    simp [linkCoeff,e,o,add_comm]
  · intro s _ h
    rw [term_scaled]
    have hbad : ∃ i, i ≠ j ∧ s i = true := by
      by_contra! h'
      apply h
      cases hj : s j with
      | false =>
        apply mem_insert_of_mem
        apply mem_singleton.mpr
        funext i
        by_cases hi : i = j
        · subst i; exact hj
        · simpa [o] using h' i hi
      | true =>
        apply mem_insert.mpr
        left
        funext i
        by_cases hi : i = j
        · subst i; simp [e,choiceAt,hj]
        · simpa [e,choiceAt,hi] using h' i hi
    obtain ⟨i,hi,hs⟩ := hbad
    rw [prod_eq_zero (mem_univ i) (by simp [linkCoeff,hs,hi]), zero_smul]

def Link (X : Op (Space ι κ W)) : Prop :=
  ∃ (Q : Net ι κ W Bool) (j : Fin (k+1)),
    (∀ s, opNorm (Q.left s) ≤ 1) ∧ (∀ s, opNorm (Q.right s) ≤ 1) ∧
    (∀ i s t, opNorm (Q.mid i s t) ≤ 1) ∧
    Q.term (fun _ => false) = 1 ∧ Q.term (choiceAt j) = X

theorem Link.bound {X : Op (Space ι κ W)} (h : Link X) (z : ℂ) :
    Bound (1 + z • X) 0 ‖z‖ := by
  obtain ⟨Q,j,hl,hr,hm,h0,he⟩ := h
  refine ⟨Bool,inferInstance,_,1,1,_,zero_le_one,zero_le_one,
    control_scaled Q (linkCoeff j z) hl hr hm,?_,?_⟩
  · rw [link_eval,h0,he]
  · rw [one_mul,one_mul,link_weight,add_comm]; exact Real.add_one_le_exp _

end JointAreaLaws.Net
