import JointAreaLaws.Cells.Count

/-! The wire bulk costs at most four units per pin. Its additive
constant is supported on the empty region. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix CkgGap Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {m : ℕ}
theorem X_adj (i : Fin m) : (Spins.X i).IsHermitian :=
  mono_star (p := Spins.toggle i) (fun _ => turn_turn _ _) (fun _ => by simp)

theorem X_comm (i j : Fin m) : Commute (Spins.X i) (Spins.X j) := by
  rw [Commute,SemiconjBy,Spins.X,Spins.X,mono_pair,mono_pair]
  congr 1
  exact funext fun _ => turn_comm _ _ _

theorem Z_adj (i : Fin m) : (Spins.field i).IsHermitian := by
  ext x y
  by_cases h : x = y
  · subst y;simp [conjTranspose_apply,Spins.field]
  simp [conjTranspose_apply,Spins.field,h,Ne.symm h]

theorem X_norm (i : Fin m) : ‖Spins.X i‖ = 1 := opNorm_unitary (Spins.X_unit i)

theorem Z_norm (i : Fin m) : ‖Spins.field i‖ = 1 := by
  apply opNorm_unitary
  constructor <;> rw [star_eq_conjTranspose,(Z_adj i).eq,Spins.field_square]

theorem local_h (i j : Fin (m+1)) : (Spins.localOp i j).IsHermitian := by
  rw [Spins.localOp];split
  · exact (Z_adj _).neg
  rw [IsHermitian,conjTranspose_mul,(X_adj _).eq,(X_adj _).eq,(X_comm _ _).eq]

theorem local_norm (i j : Fin (m+1)) : ‖Spins.localOp i j‖ ≤ 1 := by
  rw [Spins.localOp];split
  · rw [norm_neg,Z_norm]
  exact (norm_mul_le _ _).trans_eq (by rw [X_norm,X_norm,one_mul])

namespace Paths
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {D d k : ℕ} {Λ : Box D d} {n : I → ℕ} (P : Paths Λ n k) (e : X ≃ Λ.Config)
set_option maxHeartbeats 800000

theorem local_acts (i : I) (j u : Fin (n i+1)) :
    Acts (P.pack e) {P.place i j,P.place i u} (pathOp X n i (Spins.localOp j u)) := by
  rw [Spins.localOp]
  split
  · rw [map_neg,← neg_one_smul ℂ]
    exact ((P.field_acts e i j).mono (singleton_subset_iff.mpr (mem_insert_self _ _))).smul _
  rw [map_mul]
  exact ((P.flip_acts e i j).mono (singleton_subset_iff.mpr (mem_insert_self _ _))).mul ((P.flip_acts e i u).mono (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _))))

def pairFee (i : I) (j u : Fin (n i+1)) (z : Λ.Point) :=
  if j = u ∨ j.val = u.val+1 then atSite (P.place i j) 1 z + atSite (P.place i u) 1 z else 0

theorem pair_supply (i : I) (j u : Fin (n i+1)) :
    Supply (P.pack e) (pathOp X n i ((link (n i) j u:ℂ) • Spins.localOp j u))
      (P.pairFee i j u) := by
  by_cases h : j = u ∨ j.val = u.val+1
  · have ht : Λ.distance (P.place i j) (P.place i u) ≤ 1 := by
      rcases h with rfl|h
      · simp [Box.distance,Nat.dist]
      exact P.step _ _ _ h
    unfold pairFee; simp only [if_pos h]
    refine Supply.pair (e := P.pack e) (P.place i j) (P.place i u) ?_ ?_ ht (r := 1) ?_
    · rw [map_smul];exact (P.local_acts e _ _ _).smul _
    · apply embed_hermitian; apply (local_h j u).smul; simp [IsSelfAdjoint]
    apply (embed_norm _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (link_le _ _) (norm_nonneg _) (local_norm _ _)
  unfold pairFee; simp only [if_neg h,link_zero j u (fun he => h (Or.inl he)) (fun he => h (Or.inr he)),
    Complex.ofReal_zero,zero_smul,map_zero]
  exact Supply.zero _

theorem bulk (i : I) :
    Supply (P.pack e) (pathOp X n i (Spins.chain (n i)).D.H.mat) (fun z => 4*P.load i z) := by
  rw [Spins.ising,map_add,map_smul,map_one,map_sum]
  simp_rw [map_sum]
  let R (j u) := pathOp X n i ((link (n i) j u:ℂ) • Spins.localOp j u)
  have ht (j) := Supply.sum (e := P.pack e) univ (R j) (P.pairFee i j) (fun u _ => P.pair_supply e i j u)
  have hu := Supply.sum (e := P.pack e) univ (fun j => ∑ u,R j u) (fun j z => ∑ u,P.pairFee i j u z) (fun j _ => ht j)
  refine ((Supply.scalar (P.pack e) (Spins.bias (n i))).add hu).mono ?_
  intro z
  rw [zero_add]
  exact twice (fun j => atSite (P.place i j) 1 z) (fun j => by dsimp [atSite];split <;> simp)

end Paths
end JointAreaLaws.Cells
