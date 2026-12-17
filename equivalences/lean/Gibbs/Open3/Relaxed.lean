import Gibbs.Open3.ShortSplit

/-! # Forgetting one line syndrome

If the extra configuration has syndrome B and a distinguished bit of
B is a, clear that bit by adding B. This is a linear quotient, so all
the existing Parity lemmas apply to the average of both orientations.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d a k c n R L : ℕ} {x y : Site d} {Λ A B C D F G Ω : Region d}
  {Z : Code Λ} {s t : Bits Λ}

def clearBit (x : Site d) (B F : Region d) :=
  if x ∈ F then F ∆ B else F

lemma clear_add (x : Site d) (B F G : Region d) :
    clearBit x B (F ∆ G) = clearBit x B F ∆ clearBit x B G := by
  by_cases i : x ∈ F <;> by_cases j : x ∈ G <;>
    simp [clearBit,mem_symmDiff,i,j,symmDiff_right_comm F B G,symmDiff_assoc]
  all_goals rw [symmDiff_left_comm]; simp [add_parts (disjoint_empty_right G)]

def relax (Z : Code Λ) (x : Site d) (t : Bits Λ) : Code Λ where
  cells := Z.cells
  inside := Z.inside
  read s := clearBit x (Z.read t) (Z.read s)
  sub s := by
    rw [clearBit]
    split
    · intro y i
      exact (mem_symmDiff.mp i).elim (fun h => Z.sub s h.1) (fun h => Z.sub t h.1)
    exact Z.sub s
  plus s v := by rw [Z.plus,clear_add]

lemma relax_off (r : Z.read s = F) (k : x ∉ F) : (relax Z x t).read s = F := by
  change clearBit x _ _ = _
  rw [r,clearBit,if_neg k]

lemma relax_read (l : x ∈ Z.read t) (k : x ∉ F) :
    (relax Z x t).read s = F ↔ Z.read s = F ∨ Z.read (s ⊻ t) = F := by
  change clearBit x (Z.read t) (Z.read s) = _ ↔ _
  rw [Z.plus,clearBit]
  split
  next i => exact ⟨Or.inr,fun h => h.resolve_left fun e => k (e ▸ i)⟩
  next i =>
    exact ⟨Or.inl,fun h => h.resolve_right fun e => k
      (e ▸ mem_symmDiff.mpr (Or.inr ⟨l,i⟩))⟩

lemma relax_zero (l : x ∈ Z.read t) (h : Z.read s = Z.read t) :
    (relax Z x t).read s = ∅ := by
  apply (relax_read l (notMem_empty _)).mpr
  exact Or.inr (by rw [Z.plus,h,symmDiff_self]; rfl)

lemma relax_iff (h : y ∉ Z.read t) :
    y ∈ (relax Z x t).read s ↔ y ∈ Z.read s := by
  simp only [relax,clearBit]
  split
  · simp [mem_symmDiff,h]
  exact Iff.rfl

lemma Realized.relax (h : Realized Z c C) (i : x ∉ C) (t : Bits Λ) :
    Realized (Open3.relax Z x t) c C := by
  obtain ⟨s,e,v⟩ := h
  exact ⟨s,relax_off e i,v⟩

lemma Light.relax (h : Light Z (grid id R) c n F) (i : x ∉ F) (t : Bits Λ) :
    Light (Open3.relax Z x t) (grid id R) c n F := by
  intro C j
  exact ⟨(h C j).1,(h C j).2.relax (fun u => i ((mem_parts.mp j).1 u)) t⟩

/-- Only clusters in the tube are copied. The forgotten line is outside
every required collar, even though its syndrome is nonlocal. -/
lemma relax_copies (u : Copies Z Λ k a R c n) (w : Apart (c*n) Ω (Z.read t)) :
    Copies (relax Z x t) Ω k a R c n := by
  intro C i m o b z v s e
  have g : Disjoint (Z.read s) (hood Λ C (c*C.card)) := by
    refine disjoint_left.mpr fun y j l => ?_
    obtain ⟨_,r,h,q⟩ := mem_hood.mp l
    have f : y ∉ Z.read t := fun p => w _ (m h) _ p (q.mono (Nat.mul_le_mul_left _ z))
    exact disjoint_left.mp e ((relax_iff f).mpr j) l
  obtain ⟨r,h,l,f⟩ := u C i i o b z v s g
  exact ⟨r,relax_off h (notMem_empty _),l,f⟩

end Gibbs.Open3
