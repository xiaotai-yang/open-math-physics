import Gibbs.Open3.Fields

/-!
# Off-diagonal witness for a complex zero

A single matrix entry detects the commutator, even with complex coefficients
on all the other sites. This uses the full operator on the sample.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d : ℕ} {Λ E : Region d} {S : Sample d} {c : Site d → ℂ}

def down (Λ : Region d) : Bits Λ := fun _ => false
def oneAt (x : Λ) : Bits Λ := fun i => decide (i = x)

@[simp] lemma oneAt_self (x : Λ) : oneAt x x = true := by simp [oneAt]

lemma down_ne (x : Λ) : down Λ ≠ oneAt x := by
  intro v
  have w := congrFun v x
  simp [down] at w

@[simp] lemma lift_eq (u : E ⊆ Λ) (x y : E) : liftSite u x = liftSite u y ↔ x = y :=
  ⟨fun h => Subtype.ext (congrArg (fun z : Λ => z.val) h),congrArg _⟩

lemma x_site (x y : Λ) :
    onsite Λ (y,0) (down Λ) (oneAt x) = if y = x then 1 else 0 := by
  rw [onsite,atSite_apply]
  by_cases h : y = x
  · subst y
    have k : AgreeOff {x.val} (down Λ) (oneAt x) := by
      intro i p
      have d : i ≠ x := fun e => p (by simp [e])
      simp [down,oneAt,d]
    rw [if_pos k]
    simp [pauli,down]
  split <;> simp [pauli,down,oneAt,h]

lemma x_entry (u : E ⊆ Λ) (c : Site d → ℂ) (x : E) :
    total Λ (field E 0 c) (down Λ) (oneAt (liftSite u x)) = c x.val := by
  rw [field_total u,Matrix.sum_apply]
  simp [Matrix.smul_apply,x_site]

lemma z_difference (u : E ⊆ Λ) (c : Site d → ℂ) (x : E) :
    zValue u c (down Λ) - zValue u c (oneAt (liftSite u x)) = 2*c x.val := by
  rw [zValue,zValue,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
  · simp [down]
    ring
  intro y _ h
  simp [down,oneAt,h]

/-- A diagonal energy plus an X field which is nonzero on every site of E. -/
def Transverse (S : Sample d) (E : Region d) : Prop :=
  E ⊆ S.sites ∧ ∃ (v : S.Space → ℂ) (t : Site d → ℂ),
    (∀ x ∈ E, t x ≠ 0) ∧ S.energy.mat = diagonal v + total S.sites (field E 0 t)

lemma Transverse.entry (h : Transverse S E) (x : E) :
    S.energy.mat (down S.sites) (oneAt (liftSite h.1 x)) ≠ 0 := by
  obtain ⟨u,v,t,n,e⟩ := h
  change S.energy.mat (down S.sites) (oneAt (liftSite u x)) ≠ 0
  rw [e,Matrix.add_apply,diagonal_apply_ne _ (down_ne _),zero_add,x_entry u]
  exact n _ x.property

theorem Transverse.noncommuting (h : Transverse S E) (x : E) (v : c x.val ≠ 0) :
    ¬ Commute S.energy.mat (total S.sites (field E 2 c)) := by
  intro a
  rw [z_total h.1] at a
  have y := congrFun (congrFun a.eq (down S.sites)) (oneAt (liftSite h.1 x))
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (zValue _ _ _)] at y
  have m := mul_left_cancel₀ (h.entry x) y
  have j := z_difference h.1 c x
  rw [m,sub_self] at j
  exact (mul_ne_zero (by norm_num) v) j.symm

theorem Transverse.at_zero (h : Transverse S E)
    (q : partition (S.energy.mat + total S.sites (field E 2 c)) = 0) :
    ¬ Commute S.energy.mat (total S.sites (field E 2 c)) := by
  by_cases a : ∀ x ∈ E, c x = 0
  · rw [field_zero h.1 a,add_zero] at q
    exact (S.energy.partition_ne q).elim
  push Not at a
  obtain ⟨x,i,v⟩ := a
  exact h.noncommuting ⟨x,i⟩ v

end Gibbs.Open3
