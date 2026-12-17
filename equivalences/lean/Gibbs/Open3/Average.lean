import Gibbs.Open3.Characters

/-! # Normalization and translation of syndrome averages -/
noncomputable section
open Finset Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d r : ℕ} {Λ E F G U P Y X : Region d} {s t v b : Bits Λ} {Z : Code Λ}
  {x y z : Site d} {w : Bits Λ → ℂ} {μ : ℂ}

def translate (t : Bits Λ) (w : Bits Λ → ℂ) := fun s => w (s ⊻ t)

lemma same_avg {w' : Bits Λ → ℂ} (h : ∀ s ∈ fiber Z F, w s = w' s) : avg Z F w = avg Z F w' :=
  congrArg (· / (Parity.multiplicity Z : ℂ)) (sum_congr rfl h)

lemma moved (t : Bits Λ) (w : Bits Λ → ℂ) (F : Region d) (Z : Code Λ) :
    tally Z (F ∆ Z.read t) w = tally Z F (translate t w) := by
  apply sum_bij' (fun s _ => s ⊻ t) (fun s _ => s ⊻ t)
  · intro s h;rw [in_fiber,Z.plus,in_fiber.mp h,symmDiff_symmDiff_cancel_right]
  · intro s h;rw [in_fiber,Z.plus,in_fiber.mp h]
  · exact fun _ _ => Parity.invol _ _
  · exact fun _ _ => Parity.invol _ _
  exact fun _ _ => by simp [translate]

lemma shift_avg (l : Z.read t = ∅) (w : Bits Λ → ℂ) (F : Region d) :
    avg Z F (translate t w) = avg Z F w := by
  rw [avg,avg,← moved,l,add_parts (disjoint_empty_right _),union_empty]

lemma match_avg (l : Z.read v = ∅) (m : Match X v t) (h : Reads X w) (F : Region d) :
    avg Z F (translate t w) = avg Z F w := by
  rw [← shift_avg l w F]
  exact same_avg fun s _ => h _ _ ((show Match X s s from fun _ _ => rfl).pair m.symm)

lemma fixed_avg (Z : Code Λ) (w : Bits Λ → ℂ) (e : Z.read t = F) :
    avg Z F w = avg Z ∅ (translate t w) := by
  have m := moved t w ∅ Z
  rw [e,add_parts (disjoint_empty_left _),empty_union] at m
  rw [avg,avg,m]

lemma avg_one (e : Z.read t = F) : avg Z F (fun _ => 1) = 1 := by
  have h : (Parity.multiplicity Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos Z).ne'
  rw [fixed_avg Z _ e]
  have v : tally Z ∅ (translate t (fun _ => 1)) = (Parity.multiplicity Z : ℂ) := by
    simp [tally,translate,Parity.multiplicity]
  rw [avg,v,div_self h]

lemma avg_mul_left (u : ℂ) (w : Bits Λ → ℂ) (Z : Code Λ) (F : Region d) :
    avg Z F (fun s => u * w s) = u * avg Z F w := by
  rw [avg,avg,tally,tally,← mul_sum,mul_div_assoc]

lemma fiber_relax (j : x ∈ Z.read t) (h : x ∉ F) :
    fiber (relax Z x t) F = fiber Z F ∪ fiber Z (F ∆ Z.read t) := by
  ext s
  rw [mem_union,in_fiber,in_fiber,in_fiber,relax_read j h,Z.plus]
  exact or_congr Iff.rfl ⟨fun e => by rw [← e,symmDiff_symmDiff_cancel_right],
    fun e => by rw [e,symmDiff_symmDiff_cancel_right]⟩

lemma separate_cosets (j : x ∈ Z.read t) (h : x ∉ F) :
    Disjoint (fiber Z F) (fiber Z (F ∆ Z.read t)) := by
  refine disjoint_left.mpr fun s a b => ?_
  have e := (in_fiber.mp b).symm.trans (in_fiber.mp a)
  exact h (e ▸ mem_symmDiff.mpr (Or.inr ⟨j,h⟩))

lemma tally_relax (j : x ∈ Z.read t) (h : x ∉ F) (w : Bits Λ → ℂ) :
    tally (relax Z x t) F w = tally Z F w + tally Z F (translate t w) := by
  rw [← moved,tally,fiber_relax j h,sum_union (separate_cosets j h)];rfl

lemma mult_relax (j : x ∈ Z.read t) :
    (Parity.multiplicity (relax Z x t) : ℂ) = 2 * (Parity.multiplicity Z : ℂ) := by
  simpa [tally,Parity.multiplicity,translate,two_mul] using
    tally_relax j (notMem_empty _) (fun _ => 1)

lemma avg_relax (j : x ∈ Z.read t) (h : x ∉ F) (w : Bits Λ → ℂ) :
    avg (relax Z x t) F w = (avg Z F w + avg Z F (translate t w)) / 2 := by
  rw [avg,avg,avg,mult_relax j,tally_relax j h,← add_div,div_mul_eq_div_div_swap]

end Gibbs.Open3
