import Gibbs.Open3.LogStep

/-! # Ordered increments and additivity across a separation -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B : Finset α}
  {z p m : α → ℝ} {w : Finset α → ℂ} {x y : α}

/-- The order is fixed across all restrictions. -/
def upto (S : Finset α) (x : α) := S.filter fun y => ¬ WellOrderingRel x y

def incr (w : Finset α → ℂ) (S : Finset α) (x : α) : ℂ :=
  Complex.log (Z w (upto S x) / Z w ((upto S x).erase x))

def logZ (w : Finset α → ℂ) (S : Finset α) : ℂ := ∑ x ∈ S, incr w S x
def coeff (w : Finset α → ℂ) (S : Finset α) := Mask.part (logZ w) S

omit [DecidableEq α] in
lemma upto_sub (S : Finset α) (x : α) : upto S x ⊆ S := filter_subset _ _

omit [DecidableEq α] in
lemma mem_upto (i : x ∈ S) : x ∈ upto S x :=
  mem_filter.mpr ⟨i,irrefl _⟩

lemma last (i : S.Nonempty) :
    ∃ x ∈ S, upto S x = S ∧ ∀ y ∈ S.erase x, upto (S.erase x) y = upto S y := by
  letI : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let a := S.max' i
  have v (j) (u : j ∈ S) : j ≤ a := le_max' S j u
  refine ⟨a,max'_mem _ _,filter_true_of_mem (fun y u => (not_lt.mpr (v y u) : ¬ a < y)),?_⟩
  intro y j
  have b : y < a := lt_of_le_of_ne (v y (mem_erase.mp j).2) (mem_erase.mp j).1
  ext z
  simp only [upto,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e.symm ▸ b),h.1⟩,h.2⟩⟩

@[simp] lemma log_empty (w : Finset α → ℂ) : logZ w ∅ = 0 := by simp [logZ]
@[simp] lemma coeff_empty (w : Finset α → ℂ) : coeff w ∅ = 0 := by simp [coeff]

theorem Safe.exp (a : Safe G S z p m w) :
    Complex.exp (logZ w S) = Z w S := by
  induction S using strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|i
    · rw [e,log_empty,Complex.exp_zero,Z_empty,a.unit]
    obtain ⟨x,u,v,k⟩ := last i
    have b : logZ w S = incr w S x + logZ w (S.erase x) := by
      rw [logZ,← add_sum_erase _ _ u,logZ]
      refine congrArg (_ + ·) (sum_congr rfl fun y j => ?_)
      rw [incr,incr,k _ j]
    have l := a.ne (erase_subset x S)
    rw [b,Complex.exp_add,ih _ (erase_ssubset u) (a.shrink (erase_subset _ _)),
      incr,v,Complex.exp_log (div_ne_zero (a.ne (Subset.refl _)) l),div_mul_cancel₀ _ l]

theorem Safe.re (a : Safe G S z p m w) : (logZ w S).re = Real.log ‖Z w S‖ := by
  rw [← a.exp,Complex.norm_exp,Real.log_exp]

theorem Safe.norm (a : Safe G S z p m w) : ‖logZ w S‖ ≤ S.card := by
  apply (norm_sum_le ..).trans
  have u (x) (i : x ∈ S) : ‖incr w S x‖ ≤ 1 :=
    ((a.shrink (upto_sub S x)).log_bound (mem_upto i)).trans (a.reserve.small _ i)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum u

lemma Safe.incr_join (a : Safe G S z p m w) (i : A ⊆ S) (j : B ⊆ S)
    (h : Remote G A B) (v : x ∈ A) : incr w (A ∪ B) x = incr w A x := by
  have u := upto_sub A x
  have l := upto_sub B x
  have m := h.shrink u l
  have e : x ∉ upto B x := fun t => disjoint_left.mp h.disjoint v (l t)
  have n := a.ne (l.trans j)
  have t : upto (A ∪ B) x = upto A x ∪ upto B x := filter_union _ _ _
  rw [incr,incr,t,erase_union_distrib,erase_eq_of_notMem e,
    a.factors.sum _ (u.trans i) _ (l.trans j) m,
    a.factors.sum _ ((erase_subset _ _).trans (u.trans i)) _ (l.trans j)
      (m.shrink (erase_subset _ _) (Subset.refl _)),mul_div_mul_right _ _ n]

theorem Safe.add (a : Safe G S z p m w) (i : A ⊆ S) (j : B ⊆ S)
    (h : Remote G A B) : logZ w (A ∪ B) = logZ w A + logZ w B := by
  rw [logZ,sum_union h.disjoint,logZ,logZ]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ v => a.incr_join i j h v)
    (sum_congr rfl fun x v => by rw [union_comm,a.incr_join j i h.symm v])

theorem Safe.reconstruct (a : Safe G S z p m w) :
    Complex.exp (Z (coeff w) S) = Z w S := by
  rw [show coeff w = Mask.part (logZ w) from rfl,Mask.reconstruct,a.exp]

end Gibbs.Open3.Gas
