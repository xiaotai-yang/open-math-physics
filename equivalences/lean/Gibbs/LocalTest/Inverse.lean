import Gibbs.LocalTest.Test

/-! # An energy estimate pays for both spectral cutoffs -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}
variable {H N E : Op ι} {γ ρ : ℝ}

lemma EnergyBound.change (y : EnergyBound f F δ K ε (g H))
    (h : 0 < γ) (b : 0 ≤ δ) (k : 0 ≤ K) (e : 0 ≤ ε)
    (x : 2*ε ≤ γ*(δ/64)) (v : δ*S.card ≤ 1/2)
    (m : Placed D f j (g N)) (a : ‖N‖ ≤ γ⁻¹)
    (r : 1-E = N*H) (l : 1-E = H*N) :
    SmallChange f F δ K (g E) := by
  intro I i A p
  have u {s : ℝ} := inverse_cost (r := s) h b k e x v I (norm_nonneg A)
  have o := (embed_norm g N).trans a
  constructor
  · have t := (y _ _ _ (join p m)).1
    rw [←map_sub,←show A*(1-g E) = A-A*g E by rw [Matrix.mul_sub,mul_one],
      ← map_one g,←map_sub,r,map_mul g,←Matrix.mul_assoc]
    exact t.trans (u ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left o (norm_nonneg _))))
  · have m' := times (m.up subset_union_right (union_subset i j)) (p.up subset_union_left _)
    have t := (y _ _ _ m').2
    rw [←map_sub,←show (1-g E)*A = A-g E*A by rw [Matrix.sub_mul,one_mul],
      ←map_one g,←map_sub,l,map_mul g,Matrix.mul_assoc]
    exact t.trans (u ((norm_mul_le _ _).trans (by
      rw [mul_comm ‖g N‖]
      exact mul_le_mul_of_nonneg_left o (norm_nonneg _))))

lemma fix_projection (a : SmallChange f F δ K P)
    (m : Commute P Q) (s : ∀ B, F (B*Q) = F B ∧ F (Q*B) = F B) :
    SmallChange f F δ K (P*Q) := by
  intro I i A p
  rw [←Matrix.mul_assoc,(s _).1,m.eq,Matrix.mul_assoc,(s _).2]
  exact a I i A p

end Gibbs.LocalTest
