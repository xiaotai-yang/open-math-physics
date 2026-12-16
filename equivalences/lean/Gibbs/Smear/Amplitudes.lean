import Gibbs.Smear.Readout

/-! # The bound for all amplitudes and all idle registers -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]
open CompactChange FinitePatch Expense
variable {G : Layout d} {H : Sample d} {F : Family d}
  {U : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {M Q : H.sites → Op (Block H)} {V : Op H.Space}
  {u : ℝ}


lemma zero (H : Sample d) (Q : H.sites → Op (Block H)) :
    count H Q 0 = 0 := by
  rw [count,show Alignment.vec (0 : Op H.Space) = 0 from rfl]
  simp

lemma bound (t : Controls H Q b C c) (m : Contract.Good d q C c u) (l : step d ≤ q)
    (h : ∀ i : H.sites, Tiny (FinitePatch.base d) i.val q a (M i))
    (g : ∀ i, M i * (reference H).mat = 0) (V : Op H.Space) :
    count H (grams H M) V ≤ constant d q a u * count H Q V := by
  by_cases e : V = 0
  · rw [e,zero,zero,mul_zero]
  obtain ⟨U,T,f,j⟩ := t.prepared
  obtain ⟨r,k,p⟩ := rescaled e
  have z := normalized f j (renders_state p) m l h g
  rw [count_smul,count_smul,mul_left_comm _ (r^2)] at z
  exact le_of_mul_le_mul_left z (sq_pos_of_pos k)

variable {κ : Type} [Fintype κ]

lemma memory (t : Controls H Q b C c) (m : Contract.Good d q C c u) (l : step d ≤ q)
    (h : ∀ i : H.sites, Tiny (FinitePatch.base d) i.val q a (M i))
    (g : ∀ i, M i * (reference H).mat = 0) (Y : Op (H.Space × κ)) :
    failures H (grams H M) Y ≤ constant d q a u * failures H Q Y := by
  simp only [failures,Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => bound t m l h g _

end Gibbs.Smear
