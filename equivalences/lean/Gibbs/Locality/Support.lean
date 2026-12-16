import Gibbs.Locality.BitFlip

/-!
# Exact and approximate support from single-site tests
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {α : Type*} [DecidableEq α] {Λ X Z : Finset α}

def clearBits (Z : Finset α) (s : Bits Λ) : Bits Λ := fun i =>
  if i.val ∈ Z then false else s i

lemma clear_insert (Z : Finset α) (x : Λ) (s : Bits Λ) :
    clearBits (insert x.val Z) s = Function.update (clearBits Z s) x false := by
  funext i
  by_cases h : i = x
  · subst i
    simp [clearBits]
  · rw [Function.update_of_ne h]
    simp [clearBits, h]

lemma CentralAt.clear {x : Λ} {A : Op (Bits Λ)} (h : CentralAt x A) (s t : Bits Λ)
    (e : s x = t x) : A (Function.update s x false) (Function.update t x false) = A s t := by
  cases p : s x
  · have q : t x = false := e.symm.trans p
    rw [show Function.update s x false = s from p ▸ Function.update_eq_self x s,
      show Function.update t x false = t from q ▸ Function.update_eq_self x t]
  · have q : t x = true := e.symm.trans p
    simpa only [flipBit, p, q, Bool.not_true] using h.flip s t

lemma Central.clear {A : Op (Bits Λ)} (h : Central Z A) (s t : Bits Λ)
    (e : ∀ i : Λ, i.val ∈ Z → s i = t i) :
    A (clearBits Z s) (clearBits Z t) = A s t := by
  induction Z using Finset.induction_on with
  | empty =>
    have k (u : Bits Λ) : clearBits ∅ u = u := by funext; simp [clearBits]
    rw [k, k]
  | @insert i Z hi ih =>
    have hv : A (clearBits Z s) (clearBits Z t) = A s t :=
      ih (fun x hx => h x (mem_insert_of_mem hx)) (fun x hx => e x (mem_insert_of_mem hx))
    by_cases hi' : i ∈ Λ
    · let x : Λ := ⟨i,hi'⟩
      have ex : x.val ∈ insert i Z := mem_insert_self _ _
      have k : clearBits Z s x = clearBits Z t x := by simp [clearBits, e x ex]
      rw [clear_insert Z x, clear_insert Z x, (h x ex).clear _ _ k, hv]
    · have k (u : Bits Λ) : clearBits (insert i Z) u = clearBits Z u := by
        funext j
        have a : j.val ≠ i := by rintro rfl; exact hi' j.property
        simp [clearBits, a]
      rw [k, k, hv]

lemma clear_sdiff (h : X ⊆ Λ) (s : Bits Λ) :
    joinBits X Λ (selectBits h s) (fun _ => false) = clearBits (Λ \ X) s := by
  funext i
  by_cases k : i.val ∈ X <;> simp [joinBits, selectBits, clearBits, k, i.property]

theorem Central.support {A : Op (Bits Λ)} (h : Central (Λ \ X) A) (i : X ⊆ Λ) :
    ∃ B : Op (Bits X), localOp i B = A := by
  classical
  let add := fun s : Bits X => joinBits X Λ s (fun _ => false)
  refine ⟨A.submatrix add add, ?_⟩
  ext s t : 1
  rw [localOp_entry]
  split
  · next p =>
    simp only [submatrix_apply, add, clear_sdiff]
    exact h.clear s t fun x hx => p x (mem_sdiff.mp hx).2
  · next p =>
    unfold AgreeOff at p
    push Not at p
    obtain ⟨x,hx,k⟩ := p
    exact ((h x (mem_sdiff.mpr ⟨x.property,hx⟩)).zero s t k).symm

lemma Central.commutes {A : Op (Bits Λ)} (h : Central Z A) (i : Z ⊆ Λ)
    (B : Op (Bits Z)) : Commute A (localOp i B) := by
  have p : Central (Λ \ (Λ \ Z)) A := fun x hx =>
    h x (by simpa [x.property] using hx)
  obtain ⟨C,hC⟩ := p.support sdiff_subset
  rw [← hC]
  exact localOp_disjoint _ i sdiff_disjoint C B

theorem truncate (h : X ⊆ Λ) (A : Op (Bits Λ)) :
    ∃ B : Op (Bits X), ‖A - localOp h B‖ ≤ ∑ i ∈ Λ \ X, ‖osc Λ i A‖ := by
  obtain ⟨B,hB,k⟩ := central_approximation (sdiff_subset : Λ \ X ⊆ Λ) A
  obtain ⟨C,rfl⟩ := hB.support h
  exact ⟨C,k⟩

end Gibbs
