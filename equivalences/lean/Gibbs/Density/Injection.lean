import Gibbs.Density.Diagonal

/-! # Two signs, one diagonal and one residue determine a boundary site -/
noncomputable section
open Finset
namespace Gibbs.Density
variable {r s n t l h N R : ℕ} {Λ I W S D U : Region 2} {x y z a : Site 2}
def code (z : Site 2) (h : ℕ) (f : Site 2 → Sign) (x : Site 2) :=
  (f x,diag z (f x) x,facing (f x) x 0 % (h:ℤ))

def labels (n h : ℕ) :=
  (univ : Finset Sign) ×ˢ (Icc (-2*(n:ℤ)) (2*n) ×ˢ Ico (0:ℤ) h)

lemma labels_card (n h : ℕ) :
    (labels n h).card = 4*(4*n+1)*h := by
  have a : Fintype.card Sign = 4 := by simp [Sign]
  have e : (Icc (-2*(n:ℤ)) (2*n)).card = 4*n+1 := by rw [Int.card_Icc];omega
  have u : (Ico (0:ℤ) h).card = h := by rw [Int.card_Ico];omega
  rw [labels,card_product,card_product,card_univ,a,e,u,mul_assoc]

lemma code_mem (f : Site 2 → Sign) (k : 0 < h) (u : x ∈ ball z n) :
    code z h f x ∈ labels n h := by
  have p : 0 < (h:ℤ) := by omega
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨diag_mem _ u,mem_Ico.mpr ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩⟩⟩

lemma identify {f : Site 2 → Sign} (w : W ⊆ hood Λ I (t+h) \ hood Λ I t)
    (a : ∀ q ∈ W, Sees (t+h) I q (f q))
    (b : Near t x y) (u : x ∈ W) (v : y ∈ W) (k : code z h f x = code z h f y) :
    x = y := by
  rw [code,code,Prod.mk.injEq,Prod.mk.injEq] at k
  obtain ⟨d,e,m⟩ := k
  have r := a y v
  rw [←d] at r e m
  obtain ⟨t₁,v₁⟩ := mem_sdiff.mp (w u)
  obtain ⟨t₂,v₂⟩ := mem_sdiff.mp (w v)
  have p := (a x u).le b (hood_sub t₂) v₂ e m
  have q := r.le b.symm (hood_sub t₁) v₁ e.symm m.symm
  apply equal (p := f x)
  intro i
  have s := aligned e i
  omega

end Gibbs.Density
