import Gibbs.Triple.Auxiliary

/-! # The auxiliary projection is local and fixes the prepared register -/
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

abbrev checkAt (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) :=
  release (f := spare D G Λ) w h.unit (hood Λ {z} (2*s))

lemma check_projection (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) : Projection (checkAt w h z) := release_proj w h.unit _

lemma check_local (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) :
    Placed (D.pair G) (input D G Λ) (hood_sub : hood Λ {z} (3*s) ⊆ Λ)
      (checkAt w h z) := by
  rw [checkAt,release_eq]
  exact original ((local_act h (pass_local w hood_sub)).up (double_hood (by omega)) _)

lemma check_idle (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) (A : Op (D.V Λ)) :
    Commute (data (D.V Λ) (G.V Λ) A) (checkAt w h z) := by
  rw [checkAt,release_eq]
  exact lr _ _ _ _

lemma check_compression (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (j : z ∈ Λ) :
    let A := Rotation.act U₀ (miss w Λ {z})
    let Q := checkAt w h z
    Q * input D G Λ A * Q = view (w.state Λ) U₀ A * Q := by
  have l := local_act h (miss_local w (singleton_subset_iff.mpr j))
  have v := (second l).pull h.pull
  exact compression w h.unit (v.up (double_hood (show s+s ≤ 2*s by omega)) hood_sub)

end Gibbs.Triple
