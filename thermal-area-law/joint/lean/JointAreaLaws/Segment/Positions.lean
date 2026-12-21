import JointAreaLaws.Segment.Place

/-! Removal patterns and configurations to either side of a chosen site in any finite linear order. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Conditioning
variable {I : Type} [LinearOrder I] (i : I) {T X Y Z : Type}

abbrev Past (i : I) := {j // j < i}
abbrev Future (i : I) := {j // i < j}

def index : ((Past i ⊕ Future i) ⊕ Unit) ≃ I where
  toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (fun _ => i)
  invFun j := if h : j < i then .inl (.inl ⟨j,h⟩)
    else if h' : i < j then .inl (.inr ⟨j,h'⟩) else .inr ()
  left_inv := by
    rintro ((⟨j,h⟩|⟨j,h⟩)|⟨⟩)
    · simp [h]
    · simp [h,h.not_gt]
    simp
  right_inv j := by
    dsimp only;split_ifs <;> simp;order

def config : Full (Past i → X × Y × Z) (Future i → X × Y × Z) X Y Z ≃ (I → X × Y × Z) where
  toFun a j := if h : j < i then a.1.1.1 ⟨j,h⟩ else if h' : i < j then a.1.1.2 ⟨j,h'⟩ else (a.1.2,a.2)
  invFun x := (((fun j => x j.val,fun j => x j.val),(x i).1),(x i).2)
  left_inv a := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) ?_) ?_
    · simp [j.property]
    · simp [j.property,j.property.not_gt]
    all_goals simp
  right_inv x := by
    funext j
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h]
    · simp
    simp [h,h.not_gt]

variable [Fintype I]

theorem split_sum {T : Type} [AddCommMonoid T] (f : I → T) :
    ∑ j,f j = ((∑ j : Past i,f j.val) + ∑ j : Future i,f j.val) + f i := by
  rw [← (index i).sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (fun j : Unit => f (index i (.inr j)))];rfl

theorem split_prod {T : Type} [CommMonoid T] (f : I → T) :
    ∏ j,f j = ((∏ j : Past i,f j.val) * ∏ j : Future i,f j.val) * f i := by
  rw [← (index i).prod_comp f,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (fun j : Unit => f (index i (.inr j)))];rfl

def flags : Finset (Past i) × Finset (Future i) ≃ Others i where
  toFun p := ⟨univ.filter fun j => (∃ h : j < i,(⟨j,h⟩ : Past i) ∈ p.1) ∨
    (∃ h : i < j,(⟨j,h⟩ : Future i) ∈ p.2),by simp [Flags.marked]⟩
  invFun s := (univ.filter fun j => j.val ∈ s.val,univ.filter fun j => j.val ∈ s.val)
  left_inv p := by
    apply Prod.ext
    · ext ⟨j,hj⟩;simp [hj,hj.not_gt]
    ext ⟨j,hj⟩;simp [hj,hj.not_gt]
  right_inv s := by
    refine Subtype.ext (Finset.ext fun j => ?_)
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h,h.not_gt]
    · simp [omit_self s]
    simp [h,h.not_gt]

theorem flags_left (s : Finset (Past i)) (t : Finset (Future i)) (j : Past i) :
    j.val ∈ (flags i (s,t)).val ↔ j ∈ s := by
  rcases j with ⟨j,hj⟩;simp [flags,hj,hj.not_gt]

theorem flags_right (s : Finset (Past i)) (t : Finset (Future i)) (j : Future i) :
    j.val ∈ (flags i (s,t)).val ↔ j ∈ t := by
  rcases j with ⟨j,hj⟩;simp [flags,hj,hj.not_gt]

theorem flags_card (s : Finset (Past i)) (t : Finset (Future i)) :
    (flags i (s,t)).val.card = s.card + t.card := by
  have hs := split_sum i (fun j => if j ∈ (flags i (s,t)).val then (1:ℕ) else 0)
  simpa only [flags_left,flags_right,if_neg (omit_self (flags i (s,t))),add_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] using hs

theorem toll_pair (w : ℝ) (s : Finset (Past i)) (t : Finset (Future i)) :
    toll w (flags i (s,t)).val = toll w s + toll w t := by
  rw [toll,toll,toll,flags_card,Nat.cast_add];ring


end JointAreaLaws.Segment
