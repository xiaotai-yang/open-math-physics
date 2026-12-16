import Gibbs.Hamiltonian.Evolution
import Gibbs.Static.Cut

/-!
# Agreement on a buffer

The exterior can have an arbitrary finite-dimensional bath. Its change in
energy need only commute with every observable in the specified algebra.
There is no estimate on its norm.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {α ι κ μ : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

@[simp] lemma id_embed (A : Op ι) : StarAlgHom.id ℂ (Op ι) A = A := rfl

def Agrees {Λ Q : Finset α} (u : Q ⊆ Λ) (D : Op (Bits Λ))
    (f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ) (E : Op κ) : Prop :=
  ∀ A, Commute (E - f D) (f (localOp u A))

lemma Agrees.refl {Λ Q : Finset α} (u : Q ⊆ Λ) (D : Op (Bits Λ)) :
    Agrees u D (StarAlgHom.id ℂ _) D := by
  intro A
  simp only [id_embed, sub_self]
  exact Commute.zero_left _

lemma Agrees.restrict {Λ Q K : Finset α} {u : Q ⊆ Λ} {D : Op (Bits Λ)}
    {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Op κ} (h : Agrees u D f E)
    (k : K ⊆ Q) : Agrees (k.trans u) D f E := by
  intro A
  have p := h (localOp k A)
  rw [localOp_trans] at p
  exact p

lemma ham_add (b : ℝ) (H K A : Op ι) :
    ham b (H+K) A = ham b H A + ham b K A := by
  rw [ham_apply, ham_apply, ham_apply, add_mul, mul_add, add_sub_add_comm, smul_add]

lemma ham_eq_of_commute {H K A : Op ι} (p : Commute (H-K) A) (b : ℝ) :
    ham b H A = ham b K A := by
  have e := ham_add b (H-K) K A
  rw [ham_commute b p.symm, zero_add, sub_add_cancel] at e
  exact e

lemma Agrees.ham {Λ Q : Finset α} {u : Q ⊆ Λ} {D : Op (Bits Λ)}
    {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Op κ} (h : Agrees u D f E)
    (b : ℝ) (A : Op (Bits Q)) :
    Gibbs.ham b E (f (localOp u A)) = f (Gibbs.ham b D (localOp u A)) := by
  rw [ham_embed]
  exact ham_eq_of_commute (h A) b

variable {d R s : ℕ} {Λ Q I : Region d} {D : Interaction d} {J : ℝ}

def bridge (Λ Q : Region d) (D : Interaction d) :=
  ∑ T ∈ crossing Λ Q, term Λ D T

theorem bridge_norm (h : Q ⊆ Λ) (p : Incident Λ D J) : ‖bridge Λ Q D‖ ≤ J * Q.card := by
  apply p.norm_sum h _ sdiff_subset
  intro X hx v
  obtain ⟨k,c⟩ := mem_sdiff.mp hx
  obtain ⟨nonempty,u⟩ := mem_supports.mp k
  apply c
  apply mem_union_right
  exact mem_supports.mpr ⟨nonempty,fun x a =>
    mem_sdiff.mpr ⟨u a,fun b => Finset.disjoint_left.mp v a b⟩⟩

theorem bridge_away (r : RangeOn Λ D R) (v : hood Λ I (s+R) ⊆ Q) :
    Away (hood Λ I s) (bridge Λ Q D) := by
  apply Away.sum
  intro X hx
  obtain ⟨k,c⟩ := mem_sdiff.mp hx
  obtain ⟨ne,u⟩ := mem_supports.mp k
  by_cases z : D X = 0
  · intro i A
    rw [term_eq u, z, map_zero]
    exact Commute.zero_left _
  apply term_away u
  rw [Finset.disjoint_left]
  intro x hx' a
  obtain ⟨_,i,hi,t⟩ := mem_hood.mp a
  apply c
  apply mem_union_left
  exact mem_supports.mpr ⟨ne,fun y hy =>
    v (mem_hood.mpr ⟨u hy,i,hi,t.trans (r X k z x hx' y hy)⟩)⟩

lemma ham_cut (b : ℝ) (D : Interaction d) (u : Q ⊆ Λ) (A : Op (Bits Q)) :
    ham b (total Λ D) (localOp u A) = ham b (bridge Λ Q D) (localOp u A) +
      localOp u (ham b (total Q D) A) := by
  rw [crossing_decomp u D, ham_add, ham_add, ham_commute b (localOp_disjoint u _
    sdiff_disjoint.symm A _), add_zero, ham_embed]
  rfl

lemma agrees_cut (r : RangeOn Λ D R) (u : Q ⊆ Λ)
    (v : hood Λ I (s+R) ⊆ Q) :
    Agrees (hood_sub : hood Λ I s ⊆ Λ) (total Λ D) (StarAlgHom.id ℂ _)
      (localOp u (total Q D)) := by
  have k : hood Λ I s ⊆ Q := (hood_mono (Nat.le_add_right _ _)).trans v
  intro A
  rw [id_embed, id_embed, crossing_decomp u]
  have z : Disjoint (Λ \ Q) (hood Λ I s) := Disjoint.mono_right k sdiff_disjoint
  have q := (bridge_away r v hood_sub A).add_left
    (localOp_disjoint sdiff_subset hood_sub z (total (Λ \ Q) D) A)
  have e : localOp u (total Q D) -
      (bridge Λ Q D + (localOp u (total Q D) + localOp (sdiff_subset : Λ \ Q ⊆ Λ)
        (total (Λ \ Q) D))) =
      -(bridge Λ Q D + localOp (sdiff_subset : Λ \ Q ⊆ Λ) (total (Λ \ Q) D)) := by abel
  unfold bridge at e
  rw [e]
  exact q.neg_left

end Gibbs
