import Magnets.Planar.Exchange
import Magnets.Coins.Harris

/-! # Individual half-side events are likely when percolation occurs -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {c : Port} {σ : Pt → Bool} {f : Marks}

open Percolation.ReachOut
variable {M : ℕ} {ε δ : ℝ}

lemma eighth (o : Pt) (n r : ℕ) (c : Port) :
    fails o n r c ^ 8 ≤ chance half (axial (sampleBox o n r))
      (fun F => ¬ escapes (cube o n) (pad o n r) F) := by
  let A := Exit o n (pad o n r)
  have h := harris_all (axial (sampleBox o n r)) fair (C:=A) (grows _ _ _) univ
  apply le_trans _ (h.trans (chance_mono fair ?_))
  · have e : (univ : Finset Port).card = 8 := by simp [Port]
    rw [← e,←prod_const]
    exact le_of_eq (prod_congr rfl fun i _ => fails_eq o n r i c)
  intro F _ m k
  obtain ⟨j,g⟩ := gate_exists (pad_base o _ _) k
  exact m j (mem_univ _) g

theorem likely (h : percolates 2 half) (p : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r ≥ N, ∀ (o : Pt) (c : Port), fails o n r c ≤ ε := by
  obtain ⟨N,q⟩ := many h (show 0 < ε^8 by positivity)
  refine ⟨N,fun n i r j o c => ?_⟩
  exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) p.le
    ((eighth _ _ _ _).trans (q n i r j o))

end Planar
end Magnets
