import Gibbs.Pieces.Route

/-! # Only the step acting on a tested piece pays its distance -/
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

lemma Route.extend (w : Route θ ζ ξ l c₀ k) (u : 0 < k)
    (p : ω.Faithful) (q : θ.Faithful)
    (h : Feedback.Reset ω.mat θ.mat (clear ζ i))
    (e : trNorm (ω.mat-θ.mat) ≤ c₀ I)
    (v : Disjoint I (cover l)) : Route ω ζ ξ (I::l) c₀ k := by
  obtain ⟨a,K,N,g,t⟩ := w
  obtain ⟨D,E,b,r,s⟩ := stage (Flux.faithful p) (Flux.faithful q) u h
  refine ⟨a.add (push_eq.mpr h.send) v,_,_,b.chain g,⟨?_,?_⟩⟩
  · intro J j G y z
    rcases List.mem_cons.mp j with f | f
    · subst J
      exact ((s G z).chain (t.outside v y) b.rev (Nat.cast_nonneg k)).mono
        (by rw [add_zero];exact price_mono e _)
    · have d := v.mono_right (subset_cover f)
      exact ((r G (clear_fixed _ _ d y)).chain (t.inside f y z) b.rev
        (Nat.cast_nonneg k)).mono (zero_add _).le
  · intro R r' G y
    rw [cover,disjoint_union_right] at r'
    exact ((r G (clear_fixed _ _ r'.1.symm y)).chain (t.outside r'.2 y) b.rev
      (Nat.cast_nonneg k)).mono (zero_add _).le

theorem together (p : Plan η ζ c₀ l) (q : Plan ζ ζ c₁ l)
    (z : ζ.Faithful) (u : 0 < k)
    (h : Cleared (cover l) D)
    (g : Push D η ω) (e : Push D ζ θ) (a : ω.Faithful) (b : θ.Faithful) :
    ∃ ξ, ξ.Faithful ∧ Route ω ζ ξ l c₀ k ∧ Route θ ζ ξ l c₁ k := by
  induction p generalizing D ω θ with
  | nil => exact ⟨θ,b,empty (h.empty g e),empty rfl⟩
  | @cons I l i v x _ ih =>
    cases q with
    | cons _ _ y q =>
    obtain ⟨ω',a',g',m,j⟩ := advance x h g a z
    obtain ⟨θ',b',e',n,l'⟩ := advance y h e b z
    obtain ⟨ξ,f,r,s⟩ := ih q (h.advance i v ζ) g' e' a' b'
    exact ⟨ξ,f,r.extend u a a' m j v,s.extend u b b' n l' v⟩

end Gibbs.Pieces
