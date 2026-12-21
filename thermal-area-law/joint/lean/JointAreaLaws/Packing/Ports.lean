import JointAreaLaws.Packing.Incidence

/-! The endpoint embeddings used by the circuit. In the reversed cell the first register is the eastern end of the physical interval. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower Segment Stitch Cells Field
variable {k m q : ℕ} {A : Type} [Fintype A] [DecidableEq A]

abbrev Triple (A : Type) (k : ℕ) := Reg A k × Reg A k × Reg A k
abbrev Whole (A : Type) (k m : ℕ) := Fin m → Triple A k

def front (A : Type) (k : ℕ) := fstView A A (fun _ : Fin k => A)
def rear (A : Type) (k : ℕ) := sndView A A (fun _ : Fin k => A)

theorem series_first (V : Fin (k+2) → Op A) (h : ∀ i,V i ≠ 1 → i.val = 0) :
    series V = onFactor (front A k) (V 0) := by
  have hn (i : Fin (k+2)) (hi : i.val ≠ 0) : V i = 1 := Classical.byContradiction fun e => hi (h i e)
  have hu : V (Fin.last _) = 1 := hn _ (by simp)
  have hv (i : Fin k) : V i.castSucc.succ = 1 := hn _ (by simp)
  rw [series_eq,hu];simp only [hv,tensor_one]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change V 0 a c * (1:Op A) b d * (1:Op (Fin k → A)) x y =
    V 0 a c * (1:Op (A × (Fin k → A))) (b,x) (d,y)
  rw [← one_kronecker_one,kroneckerMap_apply,mul_assoc]

theorem series_last (V : Fin (k+2) → Op A) (h : ∀ i,V i ≠ 1 → i.val = k+1) :
    series V = onFactor (rear A k) (V (Fin.last _)) := by
  have hn (i : Fin (k+2)) (hi : i.val ≠ k+1) : V i = 1 := Classical.byContradiction fun e => hi (h i e)
  have hu : V 0 = 1 := hn _ (by simp)
  have hv (i : Fin k) : V i.castSucc.succ = 1 := hn _ (by simp;omega)
  rw [series_eq,hu];simp only [hv,tensor_one]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change (1:Op A) a c * V (Fin.last _) b d * (1:Op (Fin k → A)) x y =
    V (Fin.last _) b d * (1:Op (A × (Fin k → A))) (a,x) (c,y)
  rw [← one_kronecker_one,kroneckerMap_apply,mul_comm ((1:Op A) a c),mul_assoc]

variable (V : Family A k m)

def piece (j : Fin m) (w : Fin 3) := series fun t => V j w (flipAt w t)
def bundle (j : Fin m) := piece V j 1 ⊗ₖ (piece V j 0 ⊗ₖ piece V j 2)
def full := tensor (bundle V)

variable {V}

namespace confined
variable (h : confined q V) {j : Fin m} {w : Fin 3}
include h

theorem absent (hn : q+1 < 2*(j.val*3+w.val) ∨ 2*(j.val*3+w.val)+1 < q) :
    piece V j w = 1 := by
  apply series_id;intro i;by_contra ht
  have he := h j w (flipAt w i) ht
  unfold meets at he;omega

theorem after (he : q+1 = 2*(j.val*3+w.val)) (hw : w ≠ 2) :
    piece V j w = onFactor (front A k) (V j w 0) := by
  have hu : piece V j w = series (V j w) := by simp [piece,flipAt,hw]
  rw [hu];apply series_first
  intro i hi;have hh := h j w i hi;unfold meets at hh;omega

theorem before (he : q = 2*(j.val*3+w.val)+1) (hw : w ≠ 2) :
    piece V j w = onFactor (rear A k) (V j w (Fin.last _)) := by
  have hu : piece V j w = series (V j w) := by simp [piece,flipAt,hw]
  rw [hu];apply series_last
  intro i hi;have hh := h j w i hi;unfold meets at hh;omega

theorem reversed_after (he : q+1 = 2*(j.val*3+2)) :
    piece V j 2 = onFactor (rear A k) (V j 2 0) := by
  simp only [piece,flipAt,if_true]
  have hu (i : Fin (k+2)) (hi : V j 2 i.rev ≠ 1) : i.val = k+1 := by
    have hh := h j 2 _ hi
    simp only [meets,Fin.val_rev,show (2:Fin 3).val=2 from rfl] at hh;omega
  rw [series_last _ hu,Fin.rev_last]

theorem reversed_before (he : q = 2*(j.val*3+2)+1) :
    piece V j 2 = onFactor (front A k) (V j 2 (Fin.last _)) := by
  simp only [piece,flipAt,if_true]
  have hu (i : Fin (k+2)) (hi : V j 2 i.rev ≠ 1) : i.val = 0 := by
    have hh := h j 2 _ hi
    simp only [meets,Fin.val_rev,show (2:Fin 3).val=2 from rfl] at hh;omega
  rw [series_first _ hu,Fin.rev_zero]

theorem on_site (h₁ : 6*j.val ≤ q) (h₂ : q ≤ 6*j.val + 4) :
    full V = factor j _ (bundle V j) := by
  rw [factor_eq,oneFactor,full]
  congr 1
  funext i
  split
  · rename_i e;rw [e]
  have he (w : Fin 3) : piece V i w = 1 := h.absent (by omega)
  simp only [bundle,he,one_kronecker_one]
end confined


end JointAreaLaws.Packing
