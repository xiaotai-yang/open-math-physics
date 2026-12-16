import Gibbs.Patch.Pull

/-! # A gate consumes neither the old patch nor the unavailable layer -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

structure Fills (H : Sample d) (A C T : Region d) (U : Op (Two H)) : Prop where
  unit : U ∈ unitary (Op (Two H))
  fixed : ∀ i : A ⊆ H.sites, Fixed (region i) U
  inside : ∀ i : C ⊆ H.sites, ∀ Z, U * oneSite i Z = otherSite i Z * U
  missing : ∀ i : T ⊆ H.sites, ∀ Z, ∃ Y, U * oneSite i Z = region i Y * U

lemma makes_gate (l : A ∪ T ∪ C ⊆ H.sites) (g : Apart (40*s) A C)
    {V : Op (Two H)} (v : V ∈ unitary (Op (Two H))) (x : Fixed (region l) V) :
    Fills H A C T (exchangeOp H.sites (hood H.sites C (20*s)) * V) := by
  have a : A ⊆ A ∪ T ∪ C := Subset.trans subset_union_left subset_union_left
  have c : C ⊆ A ∪ T ∪ C := subset_union_right
  have t : T ⊆ A ∪ T ∪ C := Subset.trans subset_union_right subset_union_left
  refine ⟨(unitary _).mul_mem (perm_unitary _) v,fun _ => move_none a l x (swap_away g),
    fun i => move_inside c l x (sub_hood i),?_⟩
  intro i Z
  rw [← first_in]
  exact ⟨_,move_region t l x _⟩

variable {V : Op (Two H)} {t : T ⊆ H.sites} {c : C ⊆ H.sites}
  {y : Y ⊆ H.sites} {X : Op (Rep Y)} {P : Op (Block H)}
  {τ : State (Block H)}

lemma Fills.forget (m : Fills H A C T V) (c : C ⊆ H.sites)
    (k : Pulled τ V (sites y X) P) : Fixed (sites c) P := by
  intro Z
  apply k.commutes m.unit (m.inside c Z)
  exact same_pair (sites y) (sites c) X Z

lemma Fills.skip (m : Fills H A C T V) (t : T ⊆ H.sites) (g : Disjoint Y T)
    (k : Pulled τ V (sites y X) P) : Fixed (sites t) P := by
  intro Z
  obtain ⟨B,b⟩ := m.missing t Z
  apply k.commutes m.unit b
  have h := region_commute y t g (leftOp _ _ X) B
  rw [first_in] at h
  exact h

lemma Fills.away (m : Fills H A C T V) (a : A ⊆ H.sites) (j : I ⊆ A) (g : Disjoint Y I)
    (k : Pulled τ V (sites y X) P) : Fixed (sites (j.trans a)) P := by
  intro Z
  have b := nested_fixed j a (m.fixed a) (leftOp _ _ Z)
  rw [first_in] at b
  exact k.commutes m.unit b.eq ((separate y _ g X Z).map (leftOp _ _))

end Patch
end Gibbs
