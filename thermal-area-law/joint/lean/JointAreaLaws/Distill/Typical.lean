import JointAreaLaws.Distill.Blocks

/-! An elementary weak law for a finite experiment. Independence is
needed only across copies, with arbitrary dependence within each copy. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {X L : Type} [Fintype X] [Fintype L] [DecidableEq L]

def iid (p : X → ℝ) (x : L → X) : ℝ := ∏ i,p (x i)

omit [DecidableEq L] [Fintype X] in
theorem iid_nn {p : X → ℝ} (hp : ∀ x,0 ≤ p x) (x : L → X) :
    0 ≤ iid p x := prod_nonneg fun _ _ => hp _

theorem iid_sum {p : X → ℝ} (ht : ∑ x,p x = 1) : ∑ x : L → X,iid p x = 1 := by
  rw [show (fun x : L → X => iid p x) = fun x => ∏ i,p (x i) from rfl,
    ← Fintype.prod_sum (κ := fun _ => X) (fun (_:L) x => p x)]
  simp [ht]

theorem iid_factor (p : X → ℝ) (f : L → X → ℝ) :
    ∑ x : L → X,iid p x * ∏ i,f i (x i) = ∏ i,∑ z,p z*f i z := by
  simp only [iid,← prod_mul_distrib,Fintype.prod_sum]

theorem iid_one (p f : X → ℝ) (ht : ∑ x,p x = 1) (i : L) :
    ∑ x : L → X,iid p x * f (x i) = ∑ z,p z*f z := by
  have h := iid_factor p (fun j : L => fun z => if j=i then f z else 1)
  have e (j : L) : (∑ z,p z*(if j=i then f z else 1)) =
      if j=i then ∑ z,p z*f z else 1 := by by_cases h : j=i <;> simp [h,ht]
  simp only [e,prod_ite_eq',mem_univ,if_true] at h
  exact h

theorem iid_mean (p f : X → ℝ) (ht : ∑ x,p x = 1) :
    ∑ x : L → X,iid p x * ∑ i,f (x i) = Fintype.card L * ∑ z,p z*f z := by
  conv_lhs => arg 2;ext x;rw [mul_sum]
  rw [sum_comm]
  simp only [iid_one p f ht,sum_const,card_univ,nsmul_eq_mul]

theorem iid_cross (p f : X → ℝ) (hz : ∑ z,p z*f z = 0) {i j : L} (h : i ≠ j) :
    ∑ x : L → X,iid p x * (f (x i) * f (x j)) = 0 := by
  let g (k : L) (z : X) := if k=i then f z else 1
  let r (k : L) (z : X) := if k=j then f z else 1
  have ha (x : L → X) : (∏ k,g k (x k)*r k (x k)) = f (x i)*f (x j) := by
    rw [prod_mul_distrib];simp [g,r]
  have he := iid_factor p (fun k z => g k z * r k z)
  simp_rw [ha] at he
  rw [he];exact prod_eq_zero (mem_univ i) (by simp [g,r,h,hz])

theorem iid_square (p f : X → ℝ) (ht : ∑ x,p x = 1) (hz : ∑ z,p z*f z = 0) :
    ∑ x : L → X,iid p x * (∑ i,f (x i))^2 = Fintype.card L * ∑ z,p z*(f z)^2 := by
  have he (x : L → X) : iid p x * (∑ i,f (x i))^2 =
      ∑ i,∑ j,iid p x * (f (x i)*f (x j)) := by
    rw [sq,sum_mul]; simp only [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single i]
  · simp only [sq];exact iid_one p (fun z => f z * f z) ht i
  · exact fun j _ h => iid_cross p f hz h.symm
  simp

/-- The sum over sequences below any threshold strictly smaller than
the mean tends to zero. The proof gives a finite length for every ε. -/
theorem typical (p f : X → ℝ) (hp : ∀ x,0 ≤ p x) (ht : ∑ x,p x = 1)
    (a : ℝ) (ha : a < ∑ x,p x*f x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n →
      (∑ x : Fin n → X,if n*a ≤ ∑ i,f (x i) then 0 else iid p x) ≤ ε := by
  let b := ∑ x,p x*f x
  let g (x : X) := b-f x
  let V := ∑ x,p x*(g x)^2
  have hδ : 0 < b-a := sub_pos.mpr ha
  have hz : ∑ x,p x*g x = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,b,sub_self]
  obtain ⟨N,hN⟩ := exists_nat_gt (V / (ε*(b-a)^2))
  refine ⟨N+1,?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hV : V ≤ n*(ε*(b-a)^2) :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  apply le_of_mul_le_mul_left _ (show 0 < (n*(b-a))^2 from by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ x : Fin n → X,iid p x * (∑ i,g (x i))^2 := by
      refine sum_le_sum fun x _ => ?_
      split
      · rw [mul_zero];exact mul_nonneg (iid_nn hp x) (sq_nonneg _)
      rename_i h
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (iid_nn hp x)
      apply pow_le_pow_left₀ (by positivity) _ 2
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
    _ = n * V := by rw [iid_square p g ht hz,Fintype.card_fin]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hV hn'.le).trans_eq (by ring)

end JointAreaLaws.Distill
