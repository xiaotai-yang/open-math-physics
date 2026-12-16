import Gibbs.Triple.Input

/-! # Low open energy and the auxiliary test jointly force a site near its product state -/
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

lemma failure (h : Direct.Frame w W₀ ω η C c)
    (l : Truncates (D.pair G) (Λ := Λ) W₀ U₀ (Direct.profile d C c s))
    (t : Range (D.pair G) (Λ := Λ) U₀ s) (m : z ∈ Λ)
    (a₀ : Direct.Readout w W₀ η z A₀)
    (e : Direct.Cap (A₀-(b:ℂ) • B₀) a) (i₀ : 0 ≤ a) (j₀ : 0 ≤ b)
    (j : S ⊆ Λ) {H P : Op (D.V S)} (p : Projection P) (u : ‖P*H*P‖ ≤ γ)
    (v : ‖D.incl j H - B₀‖ ≤ ε)
    (g : 0 ≤ δ) (k : approx d C c s + (a+b*(γ+ε)) ≤ δ^2) :
    ‖input D G Λ (miss w Λ {z}) * (atData t j P * gate w t z)‖ ≤ δ := by
  have o := comparison (p.embed (D.incl j)) (h.read a₀).1 e i₀ j₀
    (compare_open (D.incl j) p u v)
  let f := data (D.V Λ) (G.V Λ)
  have z₀ : ‖f (D.incl j P) * f A₀ * f (D.incl j P)‖ ≤ a+b*(γ+ε) := by
    rw [←map_mul,←map_mul]
    exact (embed_norm _ _).trans o
  let y := map_unitary (input D G Λ) t.unit
  have b₀ := near_view h l t m a₀
  have r := auxiliary ((Direct.act_project t.unit (miss_proj w Λ {z})).embed (input D G Λ))
    (check_projection w t z) ((p.embed (D.incl j)).embed f)
    (check_idle w t z _) (check_compression w t m) b₀ z₀ g k
  rw [←act_norm y,←turn_apply y,map_mul,map_mul,turn_embed,
    atData,gate,StarAlgHom.comp_apply,StarAlgHom.comp_apply,undoOn,turn_pull,turn_pull]
  exact r
  exact t.unit

end Gibbs.Triple
