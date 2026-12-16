import Gibbs.Sweep.Increment

/-! # One layer is simultaneously small for three quantities -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {P : Region 2 → ℝ} {f : Site 2 → ℝ}

def Cheap (P : Region 2 → ℝ) (f : Site 2 → ℝ) (B θ : ℝ) (r : ℕ) (S W : Region 2) :=
  ((W \ S).card:ℝ) ≤ 4*r*B ∧ P W - P S ≤ 4*r*θ ∧ ∑ x ∈ W \ S, f x ≤ 4*r*θ

lemma cheap (v : S ⊆ W) (g : P S ≤ P W) (u : ∀ x, 0 ≤ f x)
    (b : 0 < B) (t : 0 < θ) (z : metric P f B θ W - metric P f B θ S ≤ 4*r) :
    Cheap P f B θ r S W := by
  have e : ∑ x ∈ W, f x = ∑ x ∈ W \ S, f x + ∑ x ∈ S, f x := (sum_sdiff v).symm
  have h : ((W \ S).card:ℝ)/B + ((P W - P S) + ∑ x ∈ W \ S, f x)/θ ≤ 4*r := by
    apply le_trans _ z
    rw [Tiling.difference v,metric,metric,e]
    exact le_of_eq (by ring)
  have i : 0 ≤ ∑ x ∈ W \ S, f x := sum_nonneg fun x _ => u x
  have j := (div_le_iff₀ t).mp ((le_add_of_nonneg_left
    (by positivity : 0 ≤ ((W \ S).card:ℝ)/B)).trans h)
  exact ⟨(div_le_iff₀ b).mp ((le_add_of_nonneg_right
      (div_nonneg (add_nonneg (sub_nonneg.mpr g) i) t.le)).trans h),
    (le_add_of_nonneg_right i).trans j,(le_add_of_nonneg_left (sub_nonneg.mpr g)).trans j⟩

lemma choose (b : 0 < B) (t : 0 < θ) (z : 0 < r) (A : ℕ → Region 2)
    (m : Monotone A) (u : ∀ x, 0 ≤ f x)
    (p : 0 ≤ P (A 0)) (d : ∀ n < r, P (A n) ≤ P (A (n+1)))
    (k : ((A r).card:ℝ) ≤ B*r^2) (v : P (A r) ≤ θ*r^2)
    (g : ∑ x ∈ A r, f x ≤ θ*r^2) :
    ∃ n < r, Cheap P f B θ r (A n) (A (n+1)) := by
  have e : 0 ≤ ∑ x ∈ A 0, f x := sum_nonneg fun x _ => u x
  obtain ⟨n,i,a⟩ := small_step z (fun n => metric P f B θ (A n))
    (by unfold metric; positivity) (upper b t k v g)
  exact ⟨n,i,cheap (m n.le_succ) (d n i) u b t a⟩

end Gibbs.Sweep
