import JointAreaLaws.Tree.Distribution

/-! The map to coherent placements is an isometry. Events involving
one or two specified slots are rare at every input, including inputs
entangled with a reference system. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Finset Core Equiv
set_option synthInstance.maxSize 512

variable {R C E : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {m n : ℕ}
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (u : (Address R m → Bool) → E)

def propagate (n : ℕ) (x : Data R C m n) : E :=
  √(density D x) • u (content D x)

theorem propagate_mass (n : ℕ) (x : Data R C m n) :
    ‖propagate D u n x‖^2 = density D x * ‖u (content D x)‖^2 := by
  rw [propagate,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (density_nn _ _)]

theorem propagate_sum (h : 2^m ≤ n+1) (f : (Address R m → Bool) → ℝ) :
    ∑ x : Data R C m n,density D x * f (content D x) = ∑ q,f q := by
  rw [← sum_fiberwise univ (content D)]
  refine sum_congr rfl fun q _ => ?_
  conv_rhs => rw [← one_mul (f q),← density_sum D h q,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem propagate_norm (h : 2^m ≤ n+1) :
    mass (propagate D u n) = ∑ q,‖u q‖^2 := by
  simp only [mass,propagate_mass]
  exact propagate_sum D h (fun q => ‖u q‖^2)

theorem propagate_sound {x : Data R C m n} (h : propagate D u n x ≠ 0) :
    sound D x (content D x) := by
  apply (admissible_iff _ _).mp
  by_contra he
  exact h (by simp [propagate,density,he])

theorem propagate_move {x : Data R C m n} {e} (he : openEdge D e x) :
    propagate D u n x = drag e.2 • propagate D u n (swapAt e x) := by
  have ht : content D (swapAt e x) = content D x :=
    content_eq D (v := up e) (w := down e) rfl _
  rw [propagate,propagate,balanced D he,ht,smul_smul]

theorem propagate_toll (e : Joint R m n) : toll D (propagate D u n) e = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold loadCost
  split
  · rename_i h;rw [propagate_move D u h,sub_self,norm_zero,zero_pow (by decide)]
  rfl

def pool (n : ℕ) (x : Data R C m n) : ℝ :=
  load D x * (‖u (content D x)‖^2 / totalWeight D n (content D x))

omit [NormedSpace ℝ E] in
theorem pool_gentle (n : ℕ) : Gentle D (pool D u n) 1 := by
  apply gentle_load
  · intro x
    exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => (load_pos _ _).le)
  intro x v i
  rw [one_mul,content_eq D (v := v) (w := bankSlot v.1 i) rfl]

theorem propagate_on (q) (f : Data R C m n → ℝ) :
    ∑ x with content D x = q, f x * ‖propagate D u n x‖^2 =
      ∑ x ∈ placements D n q, f x * pool D u n x := by
  rw [sum_filter,placements,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : sound D x q
  · rw [if_pos hx,if_pos hx.2.2,propagate_mass,density_in D ((sound_iff _ _ _).mpr hx),
      pool,hx.2.2]
    ring
  rw [if_neg hx]
  split
  · rename_i h;have ht : propagate D u n x = 0 :=
      of_not_not (fun he => hx (by rw [← h];exact propagate_sound D u he))
    rw [ht];simp
  rfl

theorem sparse_transfer {s : ℝ} (_hs : 0 ≤ s) (f : Data R C m n → ℝ)
    (hh : ∀ q, ∑ x ∈ placements D n q,f x*pool D u n x ≤ s*∑ x ∈ placements D n q,pool D u n x) :
    ∑ x, f x * ‖propagate D u n x‖^2 ≤ s*mass (propagate D u n) := by
  rw [← sum_fiberwise univ (content D),mass,← sum_fiberwise univ (content D)
    (fun x : Data R C m n => ‖propagate D u n x‖^2),mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [propagate_on]
  have he := propagate_on D u q (fun _ : Data R C m n => 1)
  simp only [one_mul] at he
  rw [he];exact hh _

theorem rare_single {s : ℝ} (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s)
    (hn : 2^m < n+1) (v : Slot R m n) :
    ∑ x, (if x v = D.blank then (0:ℝ) else 1) * ‖propagate D u n x‖^2 ≤
      s*mass (propagate D u n) := by
  apply sparse_transfer _ _ hs
  intro q
  simp only [ite_mul,zero_mul,one_mul]
  exact single_estimate _ q (pool_gentle D u n) zero_le_one (by simpa using hr) hn v

theorem rare_double {s : ℝ} (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s)
    (hn : 2^m < n+1) (e : Joint R m n) :
    jam D (propagate D u n) e ≤ s^2 * mass (propagate D u n) := by
  by_cases h : splitEdge e.2 = true
  · have ht := sparse_transfer D u (sq_nonneg s)
      (fun x : Data R C m n => if both D e x then (1:ℝ) else 0)
      (fun q => by
        simp only [both,ite_mul,zero_mul,one_mul]
        exact double_estimate D q (pool_gentle D u n) zero_le_one hs (by simpa using hr) hn (distinct e))
    simpa only [jam,jamCost,h,true_and,ite_mul,one_mul,zero_mul] using ht
  have hz : jam D (propagate D u n) e = 0 := sum_eq_zero fun _ _ => if_neg (fun he => h he.1)
  rw [hz]
  exact mul_nonneg (sq_nonneg _) (mass_nn _)

end JointAreaLaws.Tree
