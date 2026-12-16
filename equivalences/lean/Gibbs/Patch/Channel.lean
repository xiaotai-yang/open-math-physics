import Gibbs.Patch.Gate

/-! # The data channel only needs its available input -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

def Accurate (ρ σ : State (Rep Λ)) (t : T ⊆ Λ) (δ : ℝ) :=
  Within (ρ.onAlgebra (sites t)) (σ.onAlgebra (sites t)) δ

lemma Accurate.subset {ρ σ : State (Rep Λ)} {t : T ⊆ Λ} (k : Accurate ρ σ t δ)
    (i : I ⊆ T) : Accurate ρ σ (i.trans t) δ := by
  unfold Accurate
  rw [← sites_trans i t]
  exact nested _ _ k

lemma read_output {ρ : State (Two H)} {t : T ⊆ H.sites} (k : Joint H ρ t δ) :
    Accurate (ρ.onAlgebra (leftOp _ _)) (reference H) t δ := by
  have a := Within.restrict k (leftOp _ _)
  rw [Accurate,Within,← State.tests_iff]
  intro X
  have h := a.tests X
  rw [State.onAlgebra_mean,State.onAlgebra_mean,first_in,State.onAlgebra_mean,
    left_test,State.prod_mean,State.mean_one,mul_one] at h
  rw [State.onAlgebra_mean,State.onAlgebra_mean]
  exact h

variable {V : Op (Two H)} {τ ρ σ : State (Block H)}
  {u : U ⊆ H.sites} {y : Y ⊆ H.sites}

lemma Fills.support (m : Fills H A C T V) (a : A ⊆ H.sites) (c : C ⊆ H.sites)
    (t : T ⊆ H.sites) (g : Disjoint Y T) (l : H.sites \ U ⊆ (A \ Y) ∪ C ∪ T)
    {X : Op (Rep Y)} {P : Op (Block H)} (k : Pulled τ V (sites y X) P) :
    ∃ Z, sites u Z = P := by
  apply support_of_fixed
  have r := m.away a (sdiff_subset : A \ Y ⊆ A) sdiff_disjoint.symm k
  exact sub_fixed l _ (union_fixed _ t (union_fixed _ c r (m.forget c k)) (m.skip t g k))

lemma Fills.channel (m : Fills H A C T V) (a : A ⊆ H.sites) (c : C ⊆ H.sites)
    (t : T ⊆ H.sites) (g : Disjoint Y T) (l : H.sites \ U ⊆ (A \ Y) ∪ C ∪ T)
    (k : Accurate ρ σ u δ) (τ : State (Block H)) :
    Accurate (applyGate τ m.unit ρ) (applyGate τ m.unit σ) y δ := by
  apply distance_tests
  intro X x n
  obtain ⟨P,w⟩ := pull_exists τ V (sites y X)
  obtain ⟨Z,r⟩ := m.support a c t g l w (u := u)
  have h := w.bounds m.unit (embed_hermitian _ x)
  have d : ‖Z‖ ≤ 1 :=
    (norm_of (sites u) (r.symm ▸ h.1)).trans (by rw [r];exact h.2.trans ((embed_norm _ _).trans n))
  have j := (Within.tests k Z).trans (mul_le_of_le_one_right (Within.nonneg k) d)
  rw [State.onAlgebra_mean,State.onAlgebra_mean,r,w.mean m.unit,w.mean m.unit] at j
  rw [State.onAlgebra_mean,State.onAlgebra_mean]
  exact j

end Patch
end Gibbs
