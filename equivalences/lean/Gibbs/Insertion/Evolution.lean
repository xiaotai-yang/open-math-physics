import Gibbs.Insertion.Split

/-! # A uniform short-time propagation estimate for arbitrary functionals -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



def Follows (F : Op (Bits Λ) →L[ℂ] ℂ) (G : Energy (Bits Λ)) (H : Op (Bits Λ))
    (X : Region d) (R : ℕ) (J ε x u K : ℝ) := 0 ≤ K ∧
  ∀ t ∈ Set.Icc 0 u, Guard (track F G H x u t) X R J ε K t

lemma Split.improve (p : Split X H G R J ε) (g : Short d R J ρ)
    (t : |x| ≤ 1) (w : u ≤ ρ) (m : 0 ≤ M)
    (y : Guard (track F G H x u 0) X R J ε M 0)
    (o : Follows F G H X R J ε x u K) :
    Follows F G H X R J ε x u (max M (K/2)) := by
  refine ⟨m.trans (le_max_left _ _),?_⟩
  intro a l Y i A h
  have z := y Y i A h
  rw [penalty,mul_zero,add_zero] at z
  apply improve_path (g := fun r => track F G H x u r A) l.1 (norm_nonneg _)
    (cost_nonneg R p.nonneg.1 p.nonneg.2 X Y) z
  intro v b
  have r : v ∈ Set.Icc (0:ℝ) u := ⟨b.1,b.2.trans l.2⟩
  exact p.deriv g t r w i h o.1 (o.2 _ r)

theorem Split.propagate (p : Split X H G R J ε) (g : Short d R J ρ)
    (t : |x| ≤ 1) (e : 0 ≤ u) (w : u ≤ ρ) (m : 0 ≤ M)
    (y : Guard (track F G H x u 0) X R J ε M 0)
    (k : Supported X A) :
    ‖F (run H (vertical x*u) A)‖ ≤ M * exp (8*multiplier d R*(ε*X.card)*u) * ‖A‖ := by
  let P := Follows F G H X R J ε x u
  have i : ∃ K, P K := finite_guard (track_cont _ _ _ _ _) e X R p.nonneg.1 p.nonneg.2
  by_cases z : A = 0
  · simp [z]
  have l := mul_pos (exp_pos (8*multiplier d R*(ε*X.card)*u)) (norm_pos_iff.mpr z)
  rw [mul_assoc M,←div_le_iff₀ l]
  apply improve_bound (P := P) m (show 0 < (2:ℝ)⁻¹ by norm_num) (by norm_num) i
    (fun _ h => h.1)
  · intro K h
    rw [inv_mul_eq_div]
    exact p.improve g t w m y h
  intro K h
  have v := h.2 u ⟨e,le_rfl⟩ ∅ (empty_subset Λ) A (by simpa using k)
  rw [div_le_iff₀ l,←mul_assoc]
  simpa only [track_end,penalty,cost,card_empty,Nat.cast_zero,mul_zero,zero_add,add_zero] using v

end Gibbs.Insertion

