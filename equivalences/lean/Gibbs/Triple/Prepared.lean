import Gibbs.Triple.Approximation

/-! # A single truncation suffices for both uses of the preparation -/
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

def approx (d : ℕ) (C c : ℝ) (s : ℕ) :=
  Direct.profile d C c s * (1+((s+0+s:ℕ):ℝ))^d + Direct.profile d C c s

lemma near_view (h : Direct.Frame w W₀ ω η C c)
    (l : Truncates (D.pair G) (Λ := Λ) W₀ U₀ (Direct.profile d C c s))
    (t : Range (D.pair G) (Λ := Λ) U₀ s) (j : z ∈ Λ)
    (a : Direct.Readout w W₀ η z A₀) :
    ‖view (w.state Λ) U₀ (Rotation.act U₀ (miss w Λ {z})) -
        data (D.V Λ) (G.V Λ) A₀‖ ≤ approx d C c s := by
  let Y := Rotation.act U₀ (miss w Λ {z})
  have e := Direct.profile_pos d h.coeff c s
  have b := near_test l e.le w j
  have u := local_act t (miss_local w (singleton_subset_iff.mpr j))
  have y := (l (spare D G Λ) (second u) (small_hood (Direct.one_site z) Λ s)).2
  have p : ‖input D G Λ Y‖ ≤ 1 := (embed_norm _ _).trans
    ((act_norm t.unit _).le.trans (miss_proj w Λ {z}).bound)
  rw [←dist_eq_norm,←view_eq h.out a,approx]
  refine (dist_triangle _ (view (w.state Λ) W₀ Y) _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]
    exact (reset_dist _ _ _ _).trans (y.trans (mul_le_of_le_one_right (by positivity) p))
  · exact (view_dist _ h.unit _ _).trans ((dist_comm _ _).le.trans b)

end Gibbs.Triple
