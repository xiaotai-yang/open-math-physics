import Gibbs.Polymer.Geometry
import Gibbs.Dilute.Correlation

/-! # A lower bound on the total mass between two test supports -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

def size (A : Finset α) : ℝ := A.card

lemma bridge (h : Linked (link loc L) P) (s : P ⊆ chunks (grid loc R) S)
    (i : A ∈ P) (j : B ∈ P) (a : x ∈ A) (b : y ∈ B) :
    Near ((R+L) * ∑ C ∈ P, C.card) (loc x) (loc y) := by
  induction P using strongInductionOn generalizing A x with
  | _ P ih =>
    have k := (mem_chunks.mp (s i)).2
    by_cases e : B = A
    · subst B
      exact (width k a b).mono (Nat.mul_le_mul (Nat.le_add_right _ _)
        (single_le_sum (f := card) (fun _ _ => Nat.zero_le _) i))
    obtain ⟨Q,v,q,t,C,l,g⟩ := h.next i j e
    obtain ⟨u,iu,w,iw,z⟩ := (edge_iff k.1).mp g
    have r := ih Q (ssubset_iff_exists_subset_erase.mpr ⟨A,i,v⟩)
      q (v.trans ((erase_subset _ _).trans s)) l t iw
    apply (((width k a iu).trans (z.mono (Nat.mul_le_mul_left L (min_le_left _ _)))).trans r).mono
    rw [← Nat.add_mul,← Nat.mul_add,← add_sum_erase _ card i]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_le_sum_of_subset v) _)

def spanRate (R L : ℕ) : ℝ := ((R : ℝ) + 3*L+1)⁻¹

lemma rate_pos (R L : ℕ) : 0 < spanRate R L := by unfold spanRate; positivity

lemma span {r : ℕ} (w : Apart r X Y) :
    Span (link loc L) (chunks (grid loc R) S) size (hits loc L X) (hits loc L Y)
      (spanRate R L * r) := by
  rintro P s k ⟨A,i,u,x,a,l,t⟩ ⟨B,j,v,y,b,m,h⟩
  have g := (t.trans (bridge k s i j l m)).trans h.symm
  let N := ∑ C ∈ P, C.card
  have f (C) (c : C ∈ P) : C.card ≤ N :=
    single_le_sum (f := card) (fun _ _ => Nat.zero_le _) c
  have e : r ≤ (R+3*L+1)*N := by
    by_contra! p
    apply w u x v y
    apply g.mono
    change L*A.card + (R+L)*N + L*B.card ≤ r
    have q := Nat.mul_le_mul_left L (f A i)
    have z := Nat.mul_le_mul_left L (f B j)
    nlinarith
  rw [spanRate,inv_mul_le_iff₀ (by positivity)]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,N,Nat.cast_sum,size]
    using (Nat.cast_le (α := ℝ)).mpr e


end Gibbs.Polymer
