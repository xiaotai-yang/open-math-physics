import Gibbs.Direct.Union

/-! # Telescoping through larger and larger balls -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
variable {M : ℕ} {z : Site d} {e : ℕ → ℝ} {U₀ : Λ → Op (D.V Λ)}

structure Around (v : Vacuum D) {Λ : Region d} (Z : Op (D.V Λ))
    (z : Site d) (M : ℕ) (a : ℝ) (e : ℕ → ℝ) : Prop where
  herm : Z.IsHermitian
  zero : Z * (v.state Λ).mat = 0
  small : Cap Z a
  nearby : ∀ r ≥ M, ∃ W, Local D (hood_sub : each Λ r z ⊆ Λ) W ∧ ‖W-Z‖ ≤ e r

lemma Around.tail (b : Around v Z z M a e) (k : M ≤ r) :
    ‖Z-cut v Z (each Λ r z)‖ ≤ 4*e r := by
  obtain ⟨W,u,h⟩ := b.nearby r k
  exact cut_bound b.herm b.zero u h

lemma Around.step (b : Around v Z z M a e) (ω : State (D.V Λ)) (k : M ≤ r)
    (l : e (r+1) ≤ e r) :
    wt ω (cut v Z (each Λ (r+1) z))-wt ω (cut v Z (each Λ r z)) ≤
      8*e r * wt ω (miss v Λ (each Λ (r+1) z)) := by
  have i : each Λ r z ⊆ each Λ (r+1) z := hood_mono (Nat.le_succ _)
  have h := cut_step v b.herm ω i
  have y := b.tail (k.trans (Nat.le_succ _))
  rw [norm_sub_rev] at y
  have m := norm_sub_le_norm_sub_add_norm_sub
    (cut v Z (each Λ (r+1) z)) Z (cut v Z (each Λ r z))
  rw [wt,State.mean_diff,Complex.sub_re] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [b.tail k]) (wt_nonneg ω (miss_proj _ _ _)))

def level (v : Vacuum D) {Λ : Region d} (ω : State (D.V Λ))
    (U₀ : Λ → Op (D.V Λ)) (r : ℕ) :=
  ∑ z : Λ, wt ω (cut v (U₀ z) (each Λ r z.val))

lemma total_at (v : Vacuum D) (ω : State (D.V Λ)) (r : ℕ) :
    ∑ z : Λ, wt ω (miss v Λ (each Λ r z.val)) ≤ vol d r * losses v ω :=
  (sum_coe_sort Λ (fun z => wt ω (miss v Λ (each Λ r z)))).trans_le (sum_misses _ _ _)

lemma first_level (b : ∀ z : Λ, Around v (U₀ z) z.val M a e)
    (p : 0 ≤ a) (ω : State (D.V Λ)) : level v ω U₀ M ≤ a*vol d M*losses v ω := by
  unfold level
  refine (sum_le_sum fun z _ => (b z).small.corner (miss_proj _ _ _) ω).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (total_at _ _ _) p

lemma next_level (b : ∀ z : Λ, Around v (U₀ z) z.val M a e)
    (ω : State (D.V Λ)) (k : M ≤ r) (p : 0 ≤ e r) (l : e (r+1) ≤ e r) :
    level v ω U₀ (r+1)-level v ω U₀ r ≤ 8*e r*vol d (r+1)*losses v ω := by
  rw [level,level,←sum_sub_distrib]
  refine (sum_le_sum fun z _ => (b z).step ω k l).trans ?_
  rw [←mul_sum,mul_assoc (8*e r)]
  exact mul_le_mul_of_nonneg_left (total_at _ _ _) (by positivity)

end Direct
end Gibbs
