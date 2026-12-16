import Gibbs.Pieces.Monotone

/-! # The same decoupling bound controls every subpiece marginal -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {Λ I J R U F W : Region d} {l : List (Region d)} {i : I ⊆ Λ} {r : R ⊆ Λ}
  {η ζ ω ξ θ ψ : State (Bits Λ)} {G H : Op (Bits Λ)} {c₀ c₁ : Region d → ℝ}
  {D E K N : Generator (Bits Λ)}
open CkgGap
variable {w : F ⊆ Λ} {Y₀ : Op (Bits F)}

lemma reset_supported (ζ : State (Bits Λ)) (i : I ⊆ Λ) (g : Supported I G) :
    clear ζ i G = ζ.mean G • 1 := by
  obtain ⟨Y,rfl⟩ := Central.support g i
  rw [clear,replace_apply,reset_test,State.onAlgebra_mean]

lemma Isolated.agree (h : Isolated η ζ i U a) (g : Supported I G) (y : G.IsHermitian) :
    ‖η.mean G - ζ.mean G‖ ≤ a*‖G‖ := by
  have p := h.2 G y (g.weaken subset_union_left)
  rw [ProductTest,← replace_apply,←clear,reset_supported ζ i g,
    State.mean_smul,State.mean_one,mul_one] at p
  exact p

lemma Plan.agree (h : Plan η ζ c₀ l) (t : I ∈ l) (g : Supported I G) (y : G.IsHermitian) :
    0 ≤ c₀ I ∧ ‖η.mean G - ζ.mean G‖ ≤ c₀ I*‖G‖ := by
  induction h with
  | nil => simp at t
  | cons _ _ x _ ih =>
    rcases List.mem_cons.mp t with rfl | t
    · exact ⟨x.1,x.agree g y⟩
    · exact ih t

lemma Plan.subpiece (h : Plan η ζ c₀ l) (t : I ∈ l) (j : F ⊆ I) (w : F ⊆ Λ)
    (e : ∀ {G}, Supported I G → ξ.mean G = ζ.mean G) :
    trNorm ((η.onAlgebra (localOp w)).mat - (ξ.onAlgebra (localOp w)).mat) ≤ c₀ I := by
  apply distance_tests
  intro X x u
  have g := (Supported.of_local w X).weaken j
  have q := h.agree t g (embed_hermitian _ x)
  rw [State.onAlgebra_mean,State.onAlgebra_mean,e g]
  exact q.2.trans (mul_le_of_le_one_right q.1 ((embed_norm _ _).trans u))

lemma last_increment (h : Plan η ζ c₀ l) (t : I ∈ l) (j : F ⊆ I) (w : F ⊆ Λ)
    (e : ∀ {G}, Supported I G → ξ.mean G = ζ.mean G)
    (p : ξ.Faithful) (x : Y₀.IsHermitian) (v : ‖Y₀‖ ≤ 1) :
    m ξ.mat (localOp w Y₀) (localOp w Y₀) - m η.mat (localOp w Y₀) (localOp w Y₀) ≤
      shortfall η (localOp w) Y₀ + 2*√(c₀ I) := by
  have r := h.subpiece t j w e
  have q := (abs_le.mp ((Feedback.continuity _ _ v v).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt r) (show (0:ℝ) ≤ 2 by norm_num)))).1
  unfold shortfall
  linarith [monotone (localOp w) p x v]

end Gibbs.Pieces
