import Gibbs.Triple.Compression

/-! # Compress after preparing the auxiliary state on the second copy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

def release (v : Vacuum D) {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {V : Op (D.V Λ)}
    (u : V ∈ unitary _) (I : Region d) :=
  turn (map_unitary f u) (f (pass v Λ I))

lemma compression (v : Vacuum D) {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {V : Op (D.V Λ)}
    (u : V ∈ unitary _) (p : Placed D f i (back (f V) A)) :
    let Q := release (f := f) v u I
    Q*A*Q = reset f (v.state Λ) (back (f V) A) * Q := by
  have x := map_unitary f u
  obtain ⟨g,h⟩ := compress v p
  have c := congrArg (turn x) g
  simp only [map_mul] at c
  rw [turn_apply x (back _ _),undo x,turn_apply x (reset _ _ _),
    act_idle x (h _).symm] at c
  exact c

lemma turn_embed (f : Op ι →⋆ₐ[ℂ] Op μ) {Y : Op ι} (y : Y ∈ unitary _) (B : Op ι) :
    turn (map_unitary f y) (f B) = f (act Y B) := by
  rw [turn_apply,Rotation.act,Rotation.act,map_mul,map_mul,embed_star]

lemma release_eq (v : Vacuum D) {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {V : Op (D.V Λ)}
    (u : V ∈ unitary _) (I : Region d) :
    release (f := f) v u I = f (act V (pass v Λ I)) := turn_embed f u _

lemma release_proj (v : Vacuum D) {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {V : Op (D.V Λ)}
    (u : V ∈ unitary _) (I : Region d) : Projection (release (f := f) v u I) :=
  ((pass_proj v Λ I).embed f).embed _

end Gibbs.Triple
