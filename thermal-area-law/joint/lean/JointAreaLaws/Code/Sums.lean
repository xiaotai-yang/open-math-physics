import JointAreaLaws.Code.Reduction

/-! Finite sums and products over polynomially many indices. The element program may depend on the index and the full local context. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

class SupportsSum (A : Type) [Format A] [AddCommMonoid A] : Prop where
  total : ∀ {I : Type} {C : Context I} {L : I → List A},Calc C L → Calc C (fun i => (L i).sum)

class SupportsProd (A : Type) [Format A] [CommMonoid A] : Prop where
  total : ∀ {I : Type} {C : Context I} {L : I → List A},Calc C L → Calc C (fun i => (L i).prod)

theorem sum_via {A : Type} [Format A] [AddCommMonoid A] (g : Gauge A)
    (h : Balanced g (· + ·)) (f : ∀ (I : Type) (C : Context I) (x y : I → A),
      Calc C x → Calc C y → Calc C fun i => x i+y i) : SupportsSum A :=
  ⟨fun hl => (hl.reduce g 0 (· + ·) h f).congr fun _ => List.sum_eq_foldl.symm⟩

theorem product_via {A : Type} [Format A] [CommMonoid A] (g : Gauge A)
    (h : Balanced g (· * ·)) (f : ∀ (I : Type) (C : Context I) (x y : I → A),
      Calc C x → Calc C y → Calc C fun i => x i*y i) : SupportsProd A :=
  ⟨fun hl => (hl.reduce g 1 (· * ·) h f).congr fun _ => List.prod_eq_foldl.symm⟩

instance : SupportsSum ℕ := sum_via natural (by intro a b;dsimp [natural];nlinarith)
  (fun _ _ _ _ => Calc.add)
instance : SupportsProd ℕ := product_via natural (by intro a b;dsimp [natural];nlinarith)
  (fun _ _ _ _ => Calc.mul)

instance : SupportsSum ℤ := sum_via signed (by
    intro a b
    have ht (x y z : ℕ) (h : z ≤ x+y) : z+1 ≤ 2*(x+1)*(y+1) := by nlinarith
    exact ht _ _ _ (Int.natAbs_add_le a b))
  (fun _ _ _ _ => Calc.iadd)
instance : SupportsProd ℤ := product_via signed (by
    intro a b
    have ht (x y : ℕ) : x*y+1 ≤ 2*(x+1)*(y+1) := by nlinarith
    dsimp [signed];rw [Int.natAbs_mul];apply ht)
  (fun _ _ _ _ => Calc.imul)

instance : SupportsSum ℚ := sum_via rational rational_add (fun _ _ _ _ => Calc.qadd)
instance : SupportsProd ℚ := product_via rational rational_mul (fun _ _ _ _ => Calc.qmul)

variable {I A B : Type} [Format A] [Format B] {C : Context I} {n : I → ℕ}

namespace Calc

theorem total [AddCommMonoid A] [SupportsSum A] {L : I → List A} (h : Calc C L) :
    Calc C fun i => (L i).sum := SupportsSum.total h

theorem product [CommMonoid A] [SupportsProd A] {L : I → List A} (h : Calc C L) :
    Calc C fun i => (L i).prod := SupportsProd.total h

theorem sum [AddCommMonoid A] [SupportsSum A] (hc : Calc C n) (hn : Small C.r n)
    (F : ∀ i,Fin (n i) → A) (hf : Indexed C n F) :
    Calc C fun i => ∑ j,F i j :=
  (hc.tabulate hn F hf).total.congr fun _ => List.sum_ofFn

theorem prod [CommMonoid A] [SupportsProd A] (hc : Calc C n) (hn : Small C.r n)
    (F : ∀ i,Fin (n i) → A) (hf : Indexed C n F) :
    Calc C fun i => ∏ j,F i j :=
  (hc.tabulate hn F hf).product.congr fun _ => List.prod_ofFn

theorem sumRange [AddCommMonoid A] [SupportsSum A] (hc : Calc C n) (hn : Small C.r n)
    (F : I → ℕ → A) (hf : Indexed C n (fun i k => F i k.val)) :
    Calc C fun i => ∑ j ∈ Finset.range (n i),F i j :=
  (hc.sum hn (fun i k => F i k.val) hf).congr fun _ => Fin.sum_univ_eq_sum_range _ _

theorem prodRange [CommMonoid A] [SupportsProd A] (hc : Calc C n) (hn : Small C.r n)
    (F : I → ℕ → A) (hf : Indexed C n (fun i k => F i k.val)) :
    Calc C fun i => ∏ j ∈ Finset.range (n i),F i j :=
  (hc.prod hn (fun i k => F i k.val) hf).congr fun _ => Fin.prod_univ_eq_prod_range _ _

end Calc

instance [AddCommMonoid A] [SupportsSum A] [AddCommMonoid B] [SupportsSum B] :
    SupportsSum (A × B) where
  total := by
    intro I C L h
    have h₁ := h.map (F := fun _ => Prod.fst) (fun _ _ _ _ _ hy _ => hy.fst)
    have h₂ := h.map (F := fun _ => Prod.snd) (fun _ _ _ _ _ hy _ => hy.snd)
    have he (s : List (A × B)) : ((s.map Prod.fst).sum,(s.map Prod.snd).sum) = s.sum := by
      induction s with
      | nil => rfl
      | cons a s ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons]
                       exact congrArg (a + ·) ih
    exact (h₁.total.pair h₂.total).congr fun _ => he _


end JointAreaLaws.Code
