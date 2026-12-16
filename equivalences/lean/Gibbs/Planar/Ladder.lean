import Gibbs.Contraction.Iterate

/-! # Iterating shell contraction through nested regions -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

open Contraction
variable {d R r s n j α : ℕ} {F : Family d} {J K c γ ε : ℝ} {H : Sample d} {I S : Region d}

/-- All shells used in the same test see a common undisturbed background. -/
structure Ladder (H : Sample d) (I S : Region d) (r j : ℕ) (γ : ℝ)
    (A : ℕ → Region d) : Prop where
  start : I ⊆ A 0
  inside : ∀ h ≤ j, A h ⊆ S
  step : ∀ h < j, hood H.sites (A h) (4*r) ⊆ A (h+1)
  test : ∀ h < j, ∀ i : A h ⊆ H.sites, Diameter H i (hood H.sites (A h) r) (1-γ)

def Contracts (H : Sample d) (S : Region d) (r : ℕ) (γ ε : ℝ) : Prop :=
  ∀ {A : Region d} (i : A ⊆ H.sites), A.Nonempty → hood H.sites A (4*r) ⊆ S →
  Diameter H i (hood H.sites A r) (1-γ) →
  ∀ B C : Exterior H.sites S, ∀ w : ℝ, 0 ≤ w →
    CloseOn H B C (hood_sub : hood H.sites A (4*r) ⊆ H.sites) w →
    CloseOn H B C i ((1-γ)*w+ε)

theorem contract_ladder {A : ℕ → Region d} (f : Contracts H S r γ ε)
    (u : S ⊆ H.sites) (p : 0 ≤ γ) (q : γ ≤ 1) (e : 0 ≤ ε)
    (i : I ⊆ H.sites) (x : I.Nonempty) (h : Ladder H I S r j γ A) :
    Diameter H i S ((1-γ)^j+j*ε) := by
  have g := sub_nonneg.mpr q
  induction j generalizing I A with
  | zero => simpa using Diameter.trivial H i S
  | succ j ih =>
    have k : Ladder H (A 1) S r j γ (fun l => A (l+1)) :=
      ⟨Subset.rfl,fun l z => h.inside (l+1) (by omega),
       fun l z => h.step (l+1) (by omega),fun l z => h.test (l+1) (by omega)⟩
    have a := (h.inside 0 (by omega)).trans u
    have b := h.step 0 (by omega)
    have y := x.mono h.start
    have z := ih ((h.inside 1 (by omega)).trans u) (y.mono ((sub_hood a).trans b)) k
    intro B C
    have t := f a y (b.trans (h.inside 1 (by omega))) (h.test 0 (by omega) a)
      B C ((1-γ)^j+j*ε) (by positivity) ((z B C).subset b)
    exact (t.subset h.start).relax (iter_error (by linarith : 1-γ ≤ 1) e j)

end Gibbs.Planar
