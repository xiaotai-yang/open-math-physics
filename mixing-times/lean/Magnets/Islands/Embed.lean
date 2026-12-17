import Gibbs.CKG.Support
import Gibbs.Fourier.Signal

/-! # Exact CKG covariance with a disjoint additive Hamiltonian -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

lemma follows (T : Op μ →L[ℂ] Op ι) {L : Generator μ} {M : Generator ι}
    (h : ∀ A, T (L A) = M (T A)) (t : ℝ) (A : Op μ) :
    T (flow L t A) = flow M t (T A) := by
  apply exp_intertwine
  intro X
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,h]

def Acts (f : Op μ →⋆ₐ[ℂ] Op ι) (D : Energy μ) (K : Energy ι) : Prop :=
  ∃ B, K.mat = f D.mat + B ∧ ∀ A, Commute B (f A)

lemma Acts.rotations (a : Acts f D K) (A : Op μ) (s : ℝ) :
    f (D.rotate s A) = K.rotate s (f A) := by
  obtain ⟨B,h,k⟩ := a
  let T := f.toAlgHom.toLinearMap.toContinuousLinearMap
  have e (X) : T (ham 1 D.mat X) = ham 1 K.mat (T X) := by
    change f _ = ham 1 K.mat (f X)
    rw [ham_apply,ham_apply,h,map_smul,map_sub,map_mul,map_mul,Matrix.mul_add,
      Matrix.add_mul,(k X).eq]
    congr 1
    abel
  exact follows T e s A

variable [Nonempty ι]

lemma Acts.action (a : Acts f D K) (b : ‖P‖ ≤ 1) (Z : Op ι) :
    single K (f P) Z = ((D.modes P).embed f).action Z := by
  have p : ((D.modes P).embed f).UnitBound := by
    intro t
    rw [Modes.signal_embed]
    exact (embed_norm _ _).trans (modes_unit D b t)
  have q := modes_unit K ((embed_norm f P).trans b)
  have k : ((D.modes P).embed f).Close (K.modes (f P)) 0 := by
    intro t
    rw [Modes.signal_embed,Energy.modes_signal,Energy.modes_signal,a.rotations,sub_self,
      norm_zero,zero_mul]
  have m := Modes.action_difference le_rfl p q k Z
  rw [mul_zero,zero_mul] at m
  have m := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm m (norm_nonneg _)))
  rw [single_modes,m]

omit [Nonempty ι] in
lemma respect (h : ∀ X, Commute C (f X)) (X : Modes μ) : (X.embed f).Respects C := by
  intro w
  have e : (X.embed f).filterSum w = f (X.filterSum w) := by
    simp only [Modes.embed,Modes.filterSum,map_sum,map_smul]
    rfl
  rw [e]
  exact h _

omit [Nonempty ι] in
lemma star_commute (h : ∀ X, Commute C (f X)) : ∀ X, Commute Cᴴ (f X) := by
  intro X
  have k := (h Xᴴ).star_star
  rwa [Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,← embed_star f,
    conjTranspose_conjTranspose] at k

lemma Acts.slot (a : Acts f D K) (b : ‖P‖ ≤ 1) (h : ∀ X, Commute C (f X)) (A : Op μ) :
    single K (f P) (f A * C) = f (single D P A) * C := by
  rw [a.action b,Modes.action_right (respect h _) (respect (star_commute h) _),
    Modes.action_embed,single_modes]

end Magnets.Islands
