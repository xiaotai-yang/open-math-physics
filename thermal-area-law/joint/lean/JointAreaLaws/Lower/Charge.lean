import JointAreaLaws.Lower.Fiber

/-! First free the two neighboring tapes, then use the ring on the chosen
bond. Each tape's energy occurs at most three times in the total estimate. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Real
variable {n m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def neighbors (i : Fin n) := univ.filter fun j : Fin n => j.val+1 = i.val ∨ i.val+1 = j.val
@[simp] theorem mem_neighbors {i j : Fin n} :
    j ∈ neighbors i ↔ j.val+1 = i.val ∨ i.val+1 = j.val := by simp [neighbors]

theorem neighbors_symm (i j : Fin n) : i ∈ neighbors j ↔ j ∈ neighbors i := by
  rw [mem_neighbors,mem_neighbors];tauto

theorem neighbors_card (i : Fin n) : (neighbors i).card ≤ 2 := by
  have h : (neighbors i).image Fin.val ⊆ {i.val-1,i.val+1} := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [mem_neighbors] at hj
    simp;omega
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (card_le_card h).trans (card_le_two)

def atRest (S : Finset (Fin n)) (x : World m n) := ∀ i ∈ S, reach (x i).1 = 0
instance (S : Finset (Fin n)) (x : World m n) : Decidable (atRest S x) := by
  unfold atRest;infer_instance

omit [NeZero m] in
theorem rest_update {S : Finset (Fin n)} {j : Fin n} (h : j ∉ S) (x : World m n) (c : Clock m) :
    atRest S (Function.update x j c) ↔ atRest S x := by
  unfold atRest
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]

omit [NeZero m] in
theorem rest_access (i : Fin n) (x : World m n) (h : atRest (neighbors i) x) :
    access x i = .full := by
  have hl : openL x i := fun j hj =>
    (h j (mem_neighbors.mpr (Or.inl hj.symm))).trans_le (Nat.zero_le _)
  have hr : openR x i := fun j hj => h j (mem_neighbors.mpr (Or.inr hj.symm))
  simp [access,hl,hr]

variable (V : World m n → E) (U : Fin n → E → E)

def fiber (x : World m n) (i : Fin n) := fun c => V (Function.update x i c)

def localEnergy (i : Fin n) :=
  ∑ x ∈ frames m i, outside x i * cost (access x i) (U i) (fiber V x i)

def dirichlet := ∑ i, localEnergy V U i

def masked (i : Fin n) (S : Finset (Fin n)) :=
  ∑ x ∈ legal m n, wt x * (if atRest S x then defect (U i) (V x) else 0)

omit [NormedSpace ℝ E] in
theorem local_nn (i : Fin n) : 0 ≤ localEnergy V U i :=
  sum_nonneg fun _ _ => mul_nonneg (outside_pos _ _).le (cost_nn _ _ _)

omit [NormedSpace ℝ E] in
theorem dirichlet_nn : 0 ≤ dirichlet V U := sum_nonneg fun _ _ => local_nn _ _ _

omit [NormedSpace ℝ E] in
theorem masked_nn (i : Fin n) (S) : 0 ≤ masked V U i S :=
  sum_nonneg fun _ _ => mul_nonneg (wt_pos _).le (by split; exact defect_nn _ _;exact le_rfl)

theorem charge_one (hu : ∀ i, Isometry (U i)) (i j : Fin n) (S) (hj : j ∉ S) :
    masked V U i S ≤ 44800*cube m*localEnergy V U j + 12*masked V U i (insert j S) := by
  rw [masked,masked,split_world j,split_world j,localEnergy,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hs : atRest S x
  · have e (c : Clock m) : atRest (insert j S) (Function.update x j c) ↔ reach c.1 = 0 := by
      rw [atRest,forall_mem_insert,Function.update_self]
      exact and_iff_left ((rest_update hj x c).mpr hs)
    simp only [e,if_pos ((rest_update hj x _).mpr hs)]
    have h := mul_le_mul_of_nonneg_left
      (compare_idle (access x j) (fiber V x j) (hu i) (hu j)) (outside_pos x j).le
    unfold idleCost fiber at h
    unfold fiber
    linarith
  · have e (c : Clock m) : ¬atRest S (Function.update x j c) := mt (rest_update hj x c).mp hs
    simp only [if_neg (e _),mul_zero,sum_const_zero]
    have h := outside_pos x j
    have h' := cost_nn (access x j) (U j) (fiber V x j)
    have := cube_pos m
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (mul_nonneg h.le (sum_nonneg fun _ _ =>
        mul_nonneg (weight_pos _).le (by split;exact defect_nn _ _;exact le_rfl))))

theorem charge_free {i : Fin n} (hu : Isometry (U i)) :
    masked V U i (neighbors i) ≤ 17200*cube m*localEnergy V U i := by
  rw [masked,split_world i,localEnergy,mul_sum]
  apply sum_le_sum
  intro x _
  have hi : i ∉ neighbors i := by simp
  simp only [rest_update hi]
  by_cases e : atRest (neighbors i) x
  · simp only [if_pos e,rest_access i x e]
    rw [mul_left_comm (17200*cube m)]
    exact mul_le_mul_of_nonneg_left (compare_free (fiber V x i) hu) (outside_pos x i).le
  simp only [if_neg e,mul_zero,sum_const_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (cube_pos _).le)
    (mul_nonneg (outside_pos _ _).le (cost_nn _ _ _))

theorem charge_set (hu : ∀ i, Isometry (U i)) (i : Fin n) (J S : Finset (Fin n))
    (hd : Disjoint J S) :
    masked V U i S ≤ (12:ℝ)^J.card *
      (44800*cube m*(∑ j ∈ J, localEnergy V U j)+masked V U i (J ∪ S)) := by
  induction J using Finset.induction_on generalizing S with
  | empty => simp
  | @insert j J hj ih =>
    rw [disjoint_insert_left] at hd
    have k := ih (insert j S) (disjoint_insert_right.mpr ⟨hj,hd.2⟩)
    rw [card_insert_of_notMem hj,pow_succ,sum_insert hj,insert_union,
      ← union_insert]
    refine (charge_one V U hu i j S hd.1).trans ?_
    have hh := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 12 by norm_num)
    have hp := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 12) (n := J.card))
      (show 0 ≤ cube m*localEnergy V U j from mul_nonneg (cube_pos _).le (local_nn _ _ _))
    linarith [mul_nonneg (cube_pos m).le (local_nn V U j)]

theorem charge_bond (hu : ∀ i, Isometry (U i)) (i : Fin n) :
    ∑ x ∈ legal m n, wt x * defect (U i) (V x) ≤
      6500000*cube m * (localEnergy V U i + ∑ j ∈ neighbors i,localEnergy V U j) := by
  have h := charge_set V U hu i (neighbors i) ∅ (disjoint_empty_right _)
  rw [union_empty] at h
  have he : masked V U i ∅ = ∑ x ∈ legal m n, wt x*defect (U i) (V x) := by simp [masked,atRest]
  rw [he] at h
  apply h.trans
  have hp := cube_pos m
  have he' := sum_nonneg (s := neighbors i) fun j _ => local_nn V U j
  have hl := local_nn V U i
  have hr : (12:ℝ)^(neighbors i).card ≤ 144 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12) (neighbors_card i)).trans_eq (by norm_num)
  refine (mul_le_mul hr (add_le_add le_rfl (charge_free V U (i := i) (hu i)))
    (add_nonneg (by positivity) (masked_nn V U _ _)) (by norm_num)).trans ?_
  linarith [mul_nonneg hp.le hl,mul_nonneg hp.le he']

theorem charge_total (hu : ∀ i, Isometry (U i)) :
    ∑ x ∈ legal m n, wt x * ∑ i, defect (U i) (V x) ≤
      19500000*cube m * dirichlet V U := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => charge_bond V U hu i)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have h : (∑ i, ∑ j ∈ neighbors i,localEnergy V U j) ≤ 2*dirichlet V U := by
    have he : (∑ i, ∑ j ∈ neighbors i,localEnergy V U j) =
        ∑ j,(neighbors j).card*localEnergy V U j := by
      unfold neighbors
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← nsmul_eq_mul,← sum_const,sum_filter]
      exact sum_congr rfl fun _ _ => if_congr or_comm rfl rfl
    rw [he,dirichlet,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast neighbors_card i) (local_nn _ _ _)
  unfold dirichlet at *
  linarith [mul_le_mul_of_nonneg_left h (cube_pos m).le]

end JointAreaLaws.Lower.Tape
