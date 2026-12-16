import Gibbs.CompactChange.Input

/-! # Fixed-scale estimates for the doubled lattice -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Purity
variable {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
  {f g : Op H.Space →⋆ₐ[ℂ] Op μ} {D : Energy μ}

def pairError (δ : ℝ) := 4 * sqrt (δ+δ) + δ

lemma Ready.joint (q : Ready F a k s δ) (w : 6 ≤ k) (v : H ∈ F)
    (i : I ⊆ H.sites) (x : I.Nonempty) (y : Small I (a*s))
    (h : Together f g) (l : Single H I D f) (r : Single H I D g) :
    Joint H (joined D h) (sdiff_subset : H.sites \ hood H.sites I (9*s) ⊆ H.sites)
      (pairError δ) := by
  have z : Small (hood H.sites I (3*s)) ((a+6)*s) :=
    small_fatten (t := 3) y (Subset.refl _)
  have p := (q.1 H v _ hood_sub (x.mono (sub_hood i)) z _ le_rfl
    (Nat.mul_le_mul_right _ w)).2
  exact outside_pair h l r (q.2 H v I i x y) p

lemma pair_decay {u : ℕ → ℝ → ℝ} (k : DecayAt 16 u) :
    DecayAt 8 (fun s b => pairError (u s b)) := by
  have v : DecayAt (2*8) u := k
  exact (((v.add v).root.scale (by norm_num : (0:ℝ)<4)).add (k.weaken (by norm_num)))

end CompactChange
open CompactChange
variable {d R : ℕ} {F : Family d} {J : ℝ}

theorem Bounds.grid_input (b : Bounds F R J) (a k : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      BoundaryAt G ((a+18)*128+256) s δ →
      Ready G a k (128*s) (C*(δ^16 + exp (-c*s))) := by
  obtain ⟨P,q,l,e,t⟩ := base b (a+18)
  obtain ⟨K,m,L,n,p,z,u,g,w⟩ := both_bound b a k
  have y : DecayAt (2*16) (baseError P q) := base_decay l e
  have r := ((y.root.scale (by norm_num : (0:ℝ)<18)).add
    (DecayAt.scaled_exp 16 p z 128 (by norm_num))).add
      (change_bound y (DecayAt.scaled_exp _ u g 128 (by norm_num)))
  obtain ⟨C,c,h,j,a'⟩ := r
  refine ⟨C,c,h,j,fun G sub s s' δ x o v => ?_⟩
  exact (w G sub (128*s) (by omega) _ (by unfold baseError;positivity)
    (t G sub s s' δ x o v)).relax (a' s δ x o)

end Gibbs
