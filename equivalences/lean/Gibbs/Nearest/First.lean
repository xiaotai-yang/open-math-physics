import Gibbs.Nearest.Order

/-! # Exact partition by the closest failed site, with arbitrary tie breaking -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Nearest
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}


theorem first (v : Vacuum D) (Λ : Region d) (x : Site d) (S : Region d) :
    ∃ P : Site d → Region d, (∀ y ∈ S, Earlier x y S (P y)) ∧
      ∑ y ∈ S, pass v Λ (P y) * miss v Λ {y} = miss v Λ S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨fun _ => ∅,by simp,by rw [sum_empty,miss,pass_empty,sub_self]⟩
    obtain ⟨z,l,t⟩ := exists_max_image S (Weight.sep x) h
    obtain ⟨P,g,k⟩ := ih _ (erase_ssubset l)
    let Q (y : Site d) := if y = z then S.erase z else P y
    have q : Q z = S.erase z := if_pos rfl
    have e (y : Site d) (i : y ∈ S.erase z) : Q y = P y := if_neg (mem_erase.mp i).1
    refine ⟨Q,?_,?_⟩
    · intro y i
      by_cases b : y = z
      · subst y
        rw [q]
        exact final_site t
      have u := mem_erase.mpr ⟨b,i⟩
      rw [e _ u]
      exact prior (g y u) (t y i)
    have f : ∑ y ∈ S.erase z, pass v Λ (Q y) * miss v Λ {y} = miss v Λ (S.erase z) :=
      Eq.trans (sum_congr rfl fun y i => by rw [e y i]) k
    rw [←sum_erase_add _ _ l,f,q,joined v Λ l]

lemma covers (h : Earlier x y Λ I) (j : n < Weight.sep x y) : each Λ n x ⊆ I :=
  fun z p => h.inside z (in_each.mp p).1 (lt_of_le_of_lt (Weight.short (in_each.mp p).2) j)

lemma within (h : Earlier x y Λ I) (j : Weight.sep x y ≤ n) : I ⊆ each Λ n x :=
  fun z p => in_each.mpr ⟨h.subset p,(Weight.near x z).mono ((h.outside z p).trans j)⟩

end Gibbs.Nearest
