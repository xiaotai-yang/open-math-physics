import Gibbs.Trim.Tail

/-! # A single cutoff works for the full family at any prescribed moment -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}

theorem choose (h : Regular F) (p : ℕ) (e : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ {H : Sample d}, H ∈ F → ∀ (z : H.sites) (j : Axis) (l : Bool),
      Tiny (Layout.data d) z.val p ε (atSeed (rest l n) H z j) := by
  obtain ⟨R,J,b⟩ := h
  obtain ⟨K,k,m⟩ := movement d R b.nonneg
  have y := width_pos d R b.nonneg
  have a := rate_pos
  obtain ⟨r,_,_,u⟩ := Moment.threshold d p 0 (tailCost_nonneg (width d R J)) (half_pos y) e
  obtain ⟨s,_,_,v⟩ := Moment.threshold d (p+1) 0
    (mul_nonneg (add_nonneg zero_le_one a.le) k.le) (radiusRate_pos d R J) e
  let n := r+s+2*R+1
  have t : 1 ≤ n := by unfold n;omega
  refine ⟨n,t,?_⟩
  intro H i z j l
  have w := locate m k b i (stable l (width d R J) (Nat.cast_nonneg n)) z j
  apply wide_tail k.le t (by unfold n;omega : 2*R ≤ n) w
  · exact (mul_le_mul_of_nonneg_right (rest_norm b i z j l n (Nat.cast_nonneg n))
      (by positivity)).trans (u n (by unfold n;omega))
  intro f g
  exact v f (by unfold n at g;omega)

def test (H : Sample d) (T : ℝ) (z : H.sites) (j : Axis) :=
  cut H.energy (onsite H.sites (z,j)) T

theorem accurate (h : Regular F) (q : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ {H : Sample d}, H ∈ F → Axes.Accurate (test H n) q := by
  obtain ⟨n,p,r⟩ := choose h (d+q+2) (Axes.tol_pos d q)
  refine ⟨n,p,?_⟩
  intro H i z j
  have f (l : Bool) := r i z j l
  unfold atSeed rest at f
  simp only [leg_diff] at f
  exact ⟨f true,f false⟩

end Gibbs.Trim
