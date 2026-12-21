import JointAreaLaws.Lower.Exclusion

/-! A lazy complete-graph exchange step and its finite iterates. -/
noncomputable section
namespace JointAreaLaws.Lower
open Finset
variable {I : Type} [DecidableEq I]

def walk (J : Finset I) (δ : ℝ) (f : Finset I → ℝ) (U : Finset I) :=
  (1-δ*J.card^2)*f U + δ*∑ i ∈ J, ∑ j ∈ J, f (sw i j U)

theorem sw_subset {J U : Finset I} (hu : U ⊆ J) {i j : I} (hi : i ∈ J) (hj : j ∈ J) :
    sw i j U ⊆ J := by
  intro x hx
  by_cases h : x = i
  · exact h.symm ▸ hi
  by_cases h' : x = j
  · exact h'.symm ▸ hj
  exact hu (by simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hx)

@[simp] theorem sw_card (i j : I) (U : Finset I) : (sw i j U).card = U.card := card_map _

variable {J U S : Finset I} {δ : ℝ}

theorem walk_sum (J : Finset I) (δ : ℝ) {α : Type} (s : Finset α)
    (f : α → Finset I → ℝ) :
    walk J δ (fun x => ∑ i ∈ s,f i x) = fun x => ∑ i ∈ s,walk J δ (f i) x := by
  funext x
  unfold walk
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  congr 2
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => sum_comm

theorem walk_scale (J : Finset I) (δ c : ℝ) (f : Finset I → ℝ) :
    walk J δ (fun x => c * f x) = fun x => c * walk J δ f x := by
  funext x; unfold walk
  simp only [← Finset.mul_sum]
  ring

theorem walk_add (J : Finset I) (δ : ℝ) (f g : Finset I → ℝ) :
    walk J δ (fun x => f x + g x) = fun x => walk J δ f x + walk J δ g x := by
  funext x; unfold walk
  simp only [sum_add_distrib]
  ring

theorem steps_sum (n : ℕ) (J : Finset I) (δ : ℝ) {α : Type} (s : Finset α)
    (f : α → Finset I → ℝ) :
    (walk J δ)^[n] (fun x => ∑ i ∈ s,f i x) = fun x => ∑ i ∈ s,(walk J δ)^[n] (f i) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,walk_sum]

theorem steps_add (n : ℕ) (J : Finset I) (δ : ℝ) (f g : Finset I → ℝ) :
    (walk J δ)^[n] (fun x => f x + g x) =
      fun x => (walk J δ)^[n] f x + (walk J δ)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,walk_add]

theorem steps_scale (n : ℕ) (J : Finset I) (δ c : ℝ) (f : Finset I → ℝ) :
    (walk J δ)^[n] (fun x => c * f x) = fun x => c * (walk J δ)^[n] f x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,walk_scale]

theorem steps_congr {m : ℕ} (n : ℕ) {f g : Finset I → ℝ}
    (h : ∀ A ⊆ J, A.card = m → f A = g A) (hu : U ⊆ J) (hm : U.card = m) :
    (walk J δ)^[n] f U = (walk J δ)^[n] g U := by
  induction n generalizing U with
  | zero => exact h U hu hm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',walk,walk, ih hu hm]
    congr 2
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      ih (sw_subset hu hi hj) ((sw_card _ _ _).trans hm)

theorem walk_hit (hs : S ⊆ J) (hu : U ⊆ J) (δ : ℝ) :
    walk J δ (hit S) U =
      (1-2*δ*S.card*(J.card-(S.card:ℝ)+1))*hit S U +
      2*δ*(U.card-(S.card:ℝ)+1) * ∑ i ∈ S, hit (S.erase i) U := by
  have h : ∑ i ∈ J, ∑ j ∈ J, (hit S (sw i j U) - hit S U) =
      2 * ∑ i ∈ J, ∑ j ∈ J, flux S U i j := by
    simp only [swap_hit,sum_add_distrib,two_mul]
    congr 1
    exact sum_comm
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have he : ∑ i ∈ J, ∑ j ∈ J, flux S U i j =
      (U.card - (S.card:ℝ) + 1) * (∑ i ∈ S, hit (S.erase i) U) -
      S.card * ((J.card-(S.card:ℝ)+1) * hit S U) := by
    simp_rw [flux_sum hs hu]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_sub_distrib,
      ← mul_sum,sum_const,nsmul_eq_mul]
  rw [he] at h
  unfold walk
  linarith [congrArg (fun x => δ*x) h]

theorem iterate_hit {m : ℕ} (hs : S ⊆ J) (hu : U ⊆ J) (hm : U.card = m) (δ : ℝ) (n : ℕ) :
    (walk J δ)^[n+1] (hit S) U =
      (1-2*δ*S.card*(J.card-(S.card:ℝ)+1))*(walk J δ)^[n] (hit S) U +
      2*δ*(m-(S.card:ℝ)+1) * ∑ i ∈ S, (walk J δ)^[n] (hit (S.erase i)) U := by
  rw [Function.iterate_succ_apply]
  refine (steps_congr n (g := fun x =>
    (1-2*δ*S.card*(J.card-(S.card:ℝ)+1))*hit S x +
      2*δ*(m-(S.card:ℝ)+1) * ∑ i ∈ S, hit (S.erase i) x) ?_ hu hm).trans ?_
  · intro X hx e; rw [walk_hit hs hx,e]
  · rw [steps_add,steps_scale,steps_scale,steps_sum]

end JointAreaLaws.Lower
