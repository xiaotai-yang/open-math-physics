import Gibbs.Scale.Parameters

/-! # One good test at a fixed aspect gives a quadratic improvement at every fixed aspect -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
namespace Scale
variable {d R a k r s n M z : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

lemma budget_decay {u v : ℕ → ℝ → ℝ} (h : DecayAt 16 u) (b : DecayAt 4 v) (d M : ℕ) :
    DecayAt 2 (fun s x => bound d M (u s x) (v s x)) := by
  have t : DecayAt 4 u := h.weaken (by norm_num)
  have a := ((t.add b).scale zero_lt_two).add t
  have k : 0 < ((((2*(M+2)+1)^d : ℕ) : ℝ)) := by positivity
  have r : DecayAt (2*2) _ := a.scale k
  exact (r.root.scale (by norm_num : (0:ℝ)<4)).add (b.weaken (by norm_num))

lemma improve (x : 0 < s) (p : 0 ≤ δ) (q : 0 ≤ ε)
    (j : DoubleAt F (testSize d + 6) 6 (128*s) δ)
    (c : ∀ H ∈ F, Prepared H (memory d (4^d)) (Register.distance d s)
      (big d M*mesh d s) ε) :
    BoundaryAt F M (zoom d*s) (bound d (big d M) δ ε) := by
  have b : DoubleAt F (testSize d) 6 (128*s) δ := by
    intro H v I i n y
    exact j H v I i n fun _ g _ l => (y _ g _ l).mono
      (Nat.mul_le_mul_right _ (by omega))
  intro H v I i _ m
  obtain ⟨l,a⟩ := big_enough (Λ := H.sites) m
  rw [zoom_eq]
  exact reduce v i p q b _ (c H v) (room d M s) (window_eq d s) (mesh_pos x d) l a

theorem _root_.Gibbs.Bounds.improve_uniform (b : Bounds F R J) (M : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, 0 < s → R ≤ s →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → BoundaryAt G (need d) s δ →
      BoundaryAt G M (zoom d*s) (C*(δ^2+exp (-c*s))) := by
  obtain ⟨K,m,p,q,h⟩ := b.grid_input (testSize d) 6
  obtain ⟨D,n,l,e,a⟩ := b.unitary_preparation (big d M)
  have u : DecayAt 16 (fun s x => K*(x^16+exp (-m*(s:ℝ)))) :=
    ⟨K,m,p,q,fun _ _ _ _ => le_rfl⟩
  have t : DecayAt 4 (fun s x => D*(x^4+exp (-n*(s:ℝ)))) :=
    ⟨D,n,l,e,fun _ _ _ _ => le_rfl⟩
  obtain ⟨C,c,y,f,w⟩ := budget_decay u t d (big d M)
  refine ⟨C,c,y,f,fun G sub s i j δ g k v => ?_⟩
  have r := (h G sub s j δ g k v).1
  exact (Scale.improve i (by positivity) (by positivity) r
    (a G sub s i j δ g k (restrict_test v))).relax (w s δ g k)

end Scale
end Gibbs
