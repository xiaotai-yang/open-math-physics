import JointAreaLaws.Links.Cost

/-! Four signed swaps suffice for each matrix unit, with coefficients
of modulus 1/4. This also covers one-dimensional cells. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
variable {X : Type} [DecidableEq X] {i j x : X}

abbrev Phase := Bool × Bool

def root (i j : X) (k : Phase) : ℂ :=
  if i = j ∨ k.1 = false then bitSign k.2 else Complex.I * bitSign k.2

def weight (i j : X) (k : Phase) (x : X) :=
  if x = i then root i j k else if x = j then star (root i j k) else 1

theorem root_sq (i j : X) (k : Phase) : root i j k * star (root i j k) = 1 := by
  rcases k with ⟨a,b⟩
  cases b <;> unfold root <;> split <;> simp [bitSign]

theorem weight_star (i j : X) (k : Phase) (x : X) :
    weight i j k (Equiv.swap i j x) = star (weight i j k x) := by
  by_cases h : x = i
  · subst x
    by_cases he : j = i
    · subst j;simp [weight,root]
    simp [weight,he]
  by_cases g : x = j
  · subst x; simp [weight,h]
  rw [swap_apply_of_ne_of_ne h g]
  simp [weight,h,g]

theorem weight_sq (i j : X) (k : Phase) (x : X) :
    weight i j k x * weight i j k (Equiv.swap i j x) = 1 := by
  rw [weight_star]
  unfold weight
  split
  · exact root_sq _ _ _
  split
  · rw [star_star,mul_comm,root_sq]
  simp

variable [Fintype X]

def mirror (i j : X) (k : Phase) : Control X where
  op := mono (Equiv.swap i j) (weight i j k)
  adj := mono_star (swap_apply_self _ _) (weight_star _ _ _)
  sq := mono_sq (swap_apply_self _ _) (weight_sq _ _ _)

def coefficient (i j : X) (k : Phase) := star (root i j k) / 4

omit [Fintype X] in
theorem coefficient_norm (i j : X) (k : Phase) : ‖coefficient i j k‖ ≤ 1 := by
  rcases k with ⟨a,b⟩
  cases b <;> unfold coefficient root <;> split <;> norm_num [bitSign]

omit [Fintype X] in
theorem coefficient_id (i j x : X) :
    ∑ k : Phase,coefficient i j k * weight i j k x = if i = x then 1 else 0 := by
  by_cases h : x = i
  · subst x
    have he (k) : coefficient i j k * weight i j k i = 1/4 := by
      rw [coefficient,weight,if_pos rfl,div_mul_eq_mul_div,mul_comm,root_sq]
    simp [he]
  by_cases he : x = j
  · subst x
    simp [coefficient,weight,h,Ne.symm h,root,Fintype.sum_prod_type,bitSign]
    ring_nf
    simp
  rw [if_neg (Ne.symm h)]
  by_cases hij : i = j <;>
    simp [coefficient,weight,h,he,hij,root,Fintype.sum_prod_type,bitSign] <;> ring

theorem mirror_sum (i j : X) :
    ∑ k, coefficient i j k • (mirror i j k).op = Matrix.single i j 1 := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mirror,mono_entry,mul_ite,
    mul_zero,← ite_sum_zero,coefficient_id,Matrix.single_apply]
  by_cases h : i = x
  · subst x;simp
  simp [h]

end JointAreaLaws.Cells
