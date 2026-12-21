import JointAreaLaws.Core.Unsigned
import JointAreaLaws.Decode.ConditionalHeat

/-! Within any one multiplicity sector the sum of normalized
stabilizer weights is at most one. -/
noncomputable section
namespace JointAreaLaws.Core
open Matrix Gibbs Real Finset Equiv Lower
open scoped Matrix.Norms.L2Operator
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def count (x : I → C) (c : C) := (univ.filter fun i => x i = c).card

omit [DecidableEq I] [Fintype C] in
theorem count_le (x : I → C) (c : C) : count x c ≤ Fintype.card I := card_le_univ _

omit [DecidableEq I] in
theorem count_total (x : I → C) : ∑ c,count x c = Fintype.card I := by
  unfold count
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype C] [DecidableEq I] in
theorem perm_of_count {x y : I → C} (h : ∀ c, count x c = count y c) :
    ∃ p : Perm I, y ∘ p = x := by
  let f (c : C) : {i // x i = c} ≃ {i // y i = c} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype];exact h c)
  let p := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨p,funext fun i => (f (x i) ⟨i,rfl⟩).property⟩

def delta (x : I → C) := fun y => if y = x then (1:ℂ) else 0

omit [Fintype C] in
theorem orbit_diag {x y : I → C} (h : ∀ c,count x c = count y c) :
    orbit univ (delta x) x = ∑ p : Perm I, if y ∘ p = x then (1:ℝ) else 0 := by
  obtain ⟨p,hp⟩ := perm_of_count h
  have he : perms (univ : Finset I) = univ := by ext i;simp [acts]
  rw [orbit,he,← Equiv.sum_comp (Equiv.mulLeft p) (fun q : Perm I => if y ∘ q = x then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro q _
  rw [show y ∘ ⇑(Equiv.mulLeft p q) = x ∘ q by rw [← hp];rfl]
  unfold delta;split <;> simp

omit [Fintype C] in
theorem orbit_total (s : Finset (I → C))
    (hs : ∀ x ∈ s, ∀ y ∈ s,∀ c,count x c = count y c) :
    ∑ x ∈ s,orbit univ (delta x) x ≤ ((Fintype.card I).factorial:ℝ) := by
  rcases s.eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  rw [sum_congr rfl (fun x hx => orbit_diag (hs x hx y hy)),sum_comm,
    ← Fintype.card_perm]
  refine le_trans (b := ∑ _ : Perm I, (1:ℝ)) (sum_le_sum fun p _ => ?_) (by simp)
  rw [sum_ite_eq]
  split <;> norm_num

theorem smooth_sector (s : Finset (I → C)) (hs : ∀ x ∈ s, ∀ y ∈ s,∀ c,count x c = count y c)
    {t : ℝ} {K : Op (I → C)} (hk : Smooth univ t K) :
    ∑ x ∈ s,(NormedSpace.exp (-K) x x).re ≤ exp (15*Fintype.card I/t) := by
  have hp (x : I → C) : (NormedSpace.exp (-K) x x).re ≤
      exp (15*Fintype.card I/t) / (Fintype.card I).factorial * orbit univ (delta x) x := by
    have he := hk (delta x) x
    rw [card_univ,show (NormedSpace.exp (-K) *ᵥ delta x) x = NormedSpace.exp (-K) x x by
      simp [delta,mulVec,dotProduct,mul_ite]] at he
    exact (Complex.re_le_norm _).trans he
  apply (sum_le_sum fun x _ => hp x).trans
  rw [← mul_sum]
  have hn : 0 < ((Fintype.card I).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (mul_le_mul_of_nonneg_left (orbit_total s hs) (by positivity :
    0 ≤ exp (15*Fintype.card I/t) / ((Fintype.card I).factorial:ℝ))).trans_eq
  rw [div_mul_cancel₀ _ hn.ne']

end JointAreaLaws.Core
