import Gibbs.Axes.Quasi

/-! # The best finite-site constant absorbs a small replacement error -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

section
variable {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ}

lemma start (H : Op μ) (v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ) (x : Site d) (q : ℕ) :
    Bare H v x q (2*‖H‖) := by
  intro z j
  have w : 1 ≤ width x z.val ^ q := one_le_pow₀ ((show (1:ℝ) ≤ 3 by norm_num).trans
    (three _ _))
  have u (f : Op (Bits Λ) →⋆ₐ[ℂ] Op (Rep Λ)) :
      size H (v (f (onsite Λ (z,j)))) ≤ 2*‖H‖*width x z.val ^ q :=
    (rough _ _).trans (mul_le_mul_of_nonneg_left
      ((embed_norm _ _).trans ((embed_norm _ _).trans ((onsite_norm _ _).le.trans w)))
        (by positivity))
  exact ⟨u _,u _⟩

lemma descent (p : 0 ≤ K)
    (k : ∀ b : ℝ, 0 ≤ b → Bare H v x q b → Bare H v x q (K + b / 2)) :
    Bare H v x q (2*K) := by
  let S : Set ℝ := {b | 0 ≤ b ∧ Bare H v x q b}
  have e : S.Nonempty := ⟨_,by positivity,start H v x q⟩
  have a : 0 ≤ sInf S := le_csInf e (fun _ h => h.1)
  have i : Bare H v x q (sInf S) := by
    intro z j
    have g := pow_pos (Weight.pos x z.val) q
    exact ⟨(div_le_iff₀ g).mp (le_csInf e fun b h => (div_le_iff₀ g).mpr (h.2 z j).1),
      (div_le_iff₀ g).mp (le_csInf e fun b h => (div_le_iff₀ g).mpr (h.2 z j).2)⟩
  have t : sInf S ≤ K+sInf S/2 :=
    csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,k _ a i⟩
  intro z j
  have r := mul_le_mul_of_nonneg_right (show sInf S ≤ 2*K by linarith)
    (pow_pos (Weight.pos x z.val) q).le
  exact ⟨(i z j).1.trans r,(i z j).2.trans r⟩
end

end Gibbs.Axes
