import Gibbs.Open3.TotalCost
import Gibbs.Polymer.Span

/-! # Geometry of the enlarged footprints -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3
variable {d K r : ℕ} {α : Type} [DecidableEq α]
  {A B C S : Finset α} {a b : α} {X Y Λ : Region d} {x y : Site d}
  {f : α → Region d} {m : α → ℕ}

def overlap (f : α → Region d) : Graph α where
  edge a b := a = b ∨ ∃ x ∈ f a, x ∈ f b
  self _ := .inl rfl
  flip := by
    rintro a b (h|⟨x,i,j⟩)
    · exact .inl h.symm
    exact .inr ⟨x,j,i⟩

def Touches (f : α → Region d) (X : Region d) (a : α) := ∃ x ∈ X, x ∈ f a

lemma diameter (w : ∀ a ∈ S, Small (f a) (K * m a))
    (h : Linked (overlap f) C) (s : C ⊆ S)
    (i : a ∈ C) (j : b ∈ C) (u : x ∈ f a) (v : y ∈ f b) :
    Near (K * ∑ t ∈ C, m t) x y := by
  induction C using strongInductionOn generalizing a x with
  | _ C ih =>
    by_cases e : b = a
    · subst b
      exact (w _ (s i) _ u _ v).mono (Nat.mul_le_mul_left K
        (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) i))
    obtain ⟨Q,g,q,t,c,l,k⟩ := h.next i j e
    have ne := (mem_erase.mp (g l)).1
    obtain ⟨z,p,o⟩ := k.resolve_left (Ne.symm ne)
    have r := ih Q (ssubset_iff_exists_subset_erase.mpr ⟨a,i,g⟩)
      q (g.trans ((erase_subset _ _).trans s)) l t o
    apply ((w _ (s i) _ u _ p).trans r).mono
    rw [← Nat.mul_add,← add_sum_erase _ m i]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_le_sum_of_subset g) _)

def speed (K : ℕ) : ℝ := (2*(K:ℝ)+2)⁻¹

lemma speed_pos (K : ℕ) : 0 < speed K := by unfold speed; positivity

theorem overlap_span (w : ∀ a ∈ S, Small (f a) (K * m a)) (h : Apart r X Y)
    (Λ : Region d) :
    Span (overlap f) S (fun a => m a) (Touches f (hood Λ X (r/4)))
      (Touches f (hood Λ Y (r/4))) (speed K * r) := by
  rintro C s k ⟨a,i,x,l,u⟩ ⟨b,j,y,t,v⟩
  obtain ⟨_,p,o,l'⟩ := mem_hood.mp l
  obtain ⟨_,q,n,t'⟩ := mem_hood.mp t
  have e : r ≤ (2*K+2)*(∑ z ∈ C, m z) := by
    by_contra! g
    apply h p o q n
    apply ((l'.trans (diameter w k s i j u v)).trans t'.symm).mono
    rw [Nat.add_mul, Nat.mul_assoc] at g
    omega
  rw [speed,inv_mul_le_iff₀ (by positivity)]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum]
    using (Nat.cast_le (α := ℝ)).mpr e

namespace Signed

def trim (p : α → Prop) (u : Finset α → ℂ) (C : Finset α) := u (C.filter p)

lemma depends_trim (p : α → Prop) (u : Finset α → ℂ) : Depends S p (trim p u) := by
  intro U _ V _ h
  unfold trim
  congr 1
  ext a
  simp only [mem_filter,mem_union]
  exact ⟨fun ⟨i,j⟩ => ⟨i.resolve_right fun k => h ⟨a,k,j⟩,j⟩,fun ⟨i,j⟩ => ⟨.inl i,j⟩⟩

omit [DecidableEq α] in
lemma Bounded.trim {u : Finset α → ℂ} (h : Bounded S u) (p : α → Prop) :
    Bounded S (Signed.trim p u) :=
  fun _ i => h _ ((filter_subset ..).trans i)

end Signed
end Gibbs.Open3
