import Gibbs.Bicolor.Product

/-! # A correlation bound with constants independent of the test sizes -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

lemma Spread.record (w : Spread Λ k R F) (s : Strong Z k R L)
    (l : k+k ≤ R) (r : R ≤ L) (n : 0 < p)
    (a : X ⊆ Λ) (b : Y ⊆ Λ) (h : Apart R X Y)
    (f : Supported X H) (t : Supported Y J) (u : ‖H‖ ≤ 1) (v : ‖J‖ ≤ 1) :
    Record loc R L (flagset Z) X Y (mass Z p F)
      (read Z p F H) (read Z p F J) (read Z p F (H*J)) := by
  refine ⟨positive_mass _ _ _,w.mass_split s l r p,domination _ _ _ u,
    domination _ _ _ v,domination _ _ _ ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) v).trans u)),?_⟩
  intro U i V j m x y
  have g := s _ a _ b h
  have c {A B : Op (Bits Λ)} := w.probes (H := A) (J := B) g l r i j m a b h x y p
  rw [cx_mass Z n F]
  exact ⟨c f t,by simpa only [Matrix.mul_one] using c f (Supported.one _),
    by simpa only [Matrix.one_mul] using c (Supported.one _) t⟩

lemma Spread.bound (w : Spread Λ k R F) (e : F ∅ = 1) (s : Strong Z k R L)
    (l : k+k ≤ R) (r : R ≤ L) (n : 0 < p)
    (a : X ⊆ Λ) (b : Y ⊆ Λ) {m : ℕ} (o : R ≤ m) (h : Apart m X Y)
    (f : Supported X H) (t : Supported Y J) (u : ‖H‖ ≤ 1) (v : ‖J‖ ≤ 1)
    (P : Scale d R L) (z : 1 ≤ c) (g : p*(c*c) ≤ P.q)
    (k' : ∀ T ⊆ Λ, ‖F T‖ ≤ c^T.card)
    (μ : Op (Bits Λ) → ℂ)
    (eval : ∀ A, Dilute.Z (read Z p F A) (flagset Z) =
      μ A * ((Dilute.Z (mass Z p F) (flagset Z) : ℝ) : ℂ)) :
    ‖μ (H*J) - μ H * μ J‖ ≤ 2 * X.card * Real.exp (-spanRate R L * m) := by
  have j : Apart R X Y := fun _ i _ j a => h _ i _ j (a.mono o)
  exact (w.record s l r n a b j f t u v).normalized r P (sparse _) h
    (controlled Z n z g k') (mass_positive _ _ e) (eval H) (eval J) (eval (H*J))


end Gibbs.Bicolor
