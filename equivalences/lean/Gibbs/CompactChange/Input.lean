import Gibbs.CompactChange.Cost

/-! # One physical boundary test for the two replica estimates -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma smaller_aspect {a k : ℕ} (h : BoundaryAt F a s δ) (u : k ≤ a) : BoundaryAt F k s δ :=
  fun H v T t x y => h H v T t x (fun _ p _ q =>
    (y _ p _ q).mono (Nat.mul_le_mul_right _ u))

def Ready (F : Family d) (a k t : ℕ) (δ : ℝ) :=
  DoubleAt F (a+6) k t δ ∧
  ∀ H ∈ F, ∀ I, I ⊆ H.sites → I.Nonempty → Small I (a*t) → change H I t δ

lemma both_bound (b : Bounds F R J) (a k : ℕ) :
    ∃ K c L m : ℝ, 0 < K ∧ 0 < c ∧ 0 < L ∧ 0 < m ∧
    ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → BoundaryAt G (a+18) s δ →
      Ready G a k s (18 * sqrt δ + K*exp (-c*s) + changeBound δ (L*exp (-m*s))) := by
  obtain ⟨K,c,p,q,t⟩ := b.double (a+6) k
  obtain ⟨L,m,u,y,h⟩ := costs b a
  refine ⟨K,c,L,m,p,q,u,y,fun G sub s g δ x w => ?_⟩
  constructor
  · exact (t G sub s g δ x w).relax (le_add_of_nonneg_right (by unfold changeBound;positivity))
  · intro H v I i z e
    have l := change_step (b.weaken sub) v i z e x (smaller_aspect w (by omega)) (h H (sub v) s i z e)
    exact l.relax (le_add_of_nonneg_left (by positivity))

lemma Ready.relax (h : Ready F a k s δ) (u : δ ≤ ε) : Ready F a k s ε :=
  ⟨h.1.relax u,fun H v I i x y => (h.2 H v I i x y).relax u⟩

def baseError (P q : ℝ) (s : ℕ) (b : ℝ) := 2*(b^32+32*(P*exp (-q*s)))

lemma base_decay {P q : ℝ} (p : 0 < P) (h : 0 < q) : DecayAt 32 (baseError P q) :=
  ((DecayAt.power 32).add (((DecayAt.at_one 32 h).scale p).scale
    (by norm_num : (0:ℝ)<32))).scale zero_lt_two

lemma base (b : Bounds F R J) (a : ℕ) :
    ∃ P q : ℝ, 0 < P ∧ 0 < q ∧ ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      BoundaryAt G (a*128+256) s δ → BoundaryAt G a (128*s) (baseError P q s δ) := by
  obtain ⟨P,q,h,k,t⟩ := b.amplify (a*128) 32
  refine ⟨P,q,h,k,fun G sub s g δ x y w H v I i z e => ?_⟩
  rw [← mul_assoc] at e
  simpa only [baseError,Nat.cast_ofNat] using t G sub s g δ x y w H v I i z e (128*s) le_rfl

end CompactChange
end Gibbs
