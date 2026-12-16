import Gibbs.Changed.Altered
import Gibbs.Conditioning.Exterior
import Gibbs.Parent.Localization

/-! # All three Pauli constraints at a protected site -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

open CKG

lemma site_bound (g : Movement d R J C) (y : 0 < C) (b : Bounds F R J) (l : Z ∈ F)
    (x : Z.sites) (u : W ⊆ Z.sites) (E : Exterior Z.sites W)
    (k : hood Z.sites {x.val} (n+R) ⊆ W) :
    amp (altered Z E) (termAt Z.energy x) ≤
      Parent.bound d R J * C * exp (-radiusRate d R J*n) := by
  have p (a : Axis) : Source (leftOp Z.Space (Bath E.m)) Z.energy
      (onsite Z.sites (x,a)) (E.energy Z.energy) (Rows.width d R J)
      (C*exp (-radiusRate d R J*n)) :=
    ⟨RealForm.left,onsite_hermitian _ _,Rows.seed_decay Z.energy_mat (b.range Z l)
      (b.incident Z l) b.nonneg _,Rows.width_pos _ _ b.nonneg,by positivity,
        g x a n Z.herm (b.range Z l) (b.incident Z l) Z.energy_mat
          ((E.agrees u).restrict k)⟩
  refine (sum_estimate (altered Z E) Finset.univ _ (fun a _ => (p a).energy)).trans ?_
  simp only [card_univ,Axis,Fintype.card_fin,Parent.bound]
  norm_num
  exact le_of_eq (by ring)

end Gibbs.Changed
