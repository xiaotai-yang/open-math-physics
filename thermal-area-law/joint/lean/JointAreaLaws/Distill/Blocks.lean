import JointAreaLaws.Distill.Pool

/-! Tensor products in the Bell basis and sums of the classical counts. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {A B C D L I : Type}

def zip (L A B : Type) : (L → A × B) ≃ ((L → A) × (L → B)) where
  toFun u := (fun i => (u i).1,fun i => (u i).2)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def flat (L I : Type) : (L → Str I) ≃ Str (L × I) where
  toFun x p := x p.1 p.2
  invFun x i j := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (L I : Type) : (L → Label I) ≃ Label (L × I) :=
  (zip _ _ _).trans ((flat L I).prodCongr (flat L I))

variable [Fintype L] [Fintype I]

def bundle (v : L → Vec A B) : Vec (L → A) (L → B) :=
  fun z => ∏ i, v i (z.1 i,z.2 i)

def block (v : L → Wave I) : Wave (L × I) :=
  fun z => ∏ i,v i ((pack L I).symm z i)

theorem chi_pack (x y : L → Str I) : chi (flat L I x) (flat L I y) = ∏ i,chi (x i) (y i) := by
  have h (g : L → B2) (s : Finset L) : sign (∑ i ∈ s,g i) = ∏ i ∈ s,sign (g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha,sign_add,prod_insert ha,ih]
  rw [chi,Fintype.sum_prod_type,h];rfl

theorem bell_pack (e z : L → Label I) :
    bell (pack L I e) (pack L I z) = ∏ i,bell (e i) (z i) := by
  change (if flat L I (fun i => (z i).1+(z i).2) = flat L I (fun i => (e i).1) then
    chi (flat L I (fun i => (e i).2)) (flat L I (fun i => (z i).1)) else 0) = _
  simp only [(flat L I).injective.eq_iff,chi_pack]
  split
  · rename_i h
    exact prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (prod_eq_zero (mem_univ i) (show bell (e i) (z i) = 0 from if_neg hi)).symm

variable [DecidableEq L] [DecidableEq I]

theorem br_pack (v : L → Wave I) (e : L → Label I) :
    br (bell (pack L I e)) (block v) = ∏ i,br (bell (e i)) (v i) := by
  rw [br,← (pack L I).sum_comp (fun z => star (bell (pack L I e) z) * block v z)]
  simp only [bell_pack,star_prod,block,Equiv.symm_apply_apply,← prod_mul_distrib,br]
  exact (Fintype.prod_sum (κ := fun _ => Label I) (fun i x => star (bell (e i) x)*v i x)).symm

theorem prob_pack (v : L → Wave I) (e : L → Label I) :
    prob (block v) (pack L I e) = ∏ i,prob (v i) (e i) := by
  have hc : (size (L × I) : ℝ) = ∏ _ : L, (size I:ℝ) := by
    rw [size,← Fintype.card_congr (flat L I),Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]
  simp only [prob,br_pack,norm_prod,hc,prod_pow,prod_div_distrib]

def flags (S : L → Finset I) : Finset (L × I) :=
  univ.filter fun z => z.2 ∈ S z.1

omit [DecidableEq L] in
theorem flags_sum {X : Type} [AddCommMonoid X] (S : L → Finset I) (f : L × I → X) :
    ∑ x ∈ flags S, f x = ∑ l, ∑ i ∈ S l, f (l,i) := by
  rw [flags,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

omit [DecidableEq L] in
theorem flags_card (S : L → Finset I) : (flags S).card = ∑ i,(S i).card := by
  simpa using flags_sum S (fun _ => (1:ℕ))

omit [DecidableEq L] in
theorem mistakes_pack (S : L → Finset I) (e : L → Label I) :
    mistakes (flags S) (pack L I e) = ∑ i,mistakes (S i) (e i) := by
  have h {J : Type} (s : Finset J) (z : Label J) :
      mistakes s z = ∑ i ∈ s,if clean z i then 0 else 1 := by
    have hh := sum_filter (s := s) (p := fun i => ¬clean z i) (fun _ => (1:ℕ))
    simpa [mistakes] using hh
  simp only [h,flags_sum];rfl

/-- A surrogate for usable singlets. Positive mean with a linear
margin suffices. The penalty is chosen to cover both parity passes. -/
def yieldScore (S : Finset I) (e : Label I) : ℝ :=
  S.card - 2097152*(mistakes S e : ℝ)

omit [DecidableEq L] in
theorem score_pack (S : L → Finset I) (e : L → Label I) :
    yieldScore (flags S) (pack L I e) = ∑ i,yieldScore (S i) (e i) := by
  simp only [yieldScore,flags_card,mistakes_pack,Nat.cast_sum,mul_sum,sum_sub_distrib]

end JointAreaLaws.Distill
