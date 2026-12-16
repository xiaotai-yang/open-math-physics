import Gibbs.Physical.Hamiltonian

/-! # After any restriction, the energy is K times the number of retained violations -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K : ℝ} {S : Sample 2}

lemma base (q : IsCube Λ) (p : 0 ≤ K) : Marked.Base Λ (table k G K) stride (limit K) := by
  refine ⟨q,hermitian,by have h := at_least;unfold scale at h;omega,
    mul_nonneg (Nat.cast_nonneg _) p,finite_range,norm_limit p,?_⟩
  intro X i Y j
  obtain ⟨_,x⟩ := diagonal_term (k := k) (G := G) (K := K) (mem_supports.mp i).2
  obtain ⟨_,y⟩ := diagonal_term (k := k) (G := G) (K := K) (mem_supports.mp j).2
  rw [x,y,Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext
  exact mul_comm _ _

lemma each (l : Label k) :
    total Λ (Assembly.single (support l) (cost G K l)) =
      diagonal fun s => if tagAt l ∈ (code G Λ).read s then (K:ℂ) else 0 := by
  unfold cost support
  by_cases h : foot (cell l) ⊆ Λ
  · rw [Assembly.inside h (foot_nonempty _),localOp_diagonal]
    congr 1
    funext s
    simp only [tagAt,fault_at,h,true_and,check,look h,apply_ite Complex.ofReal,Complex.ofReal_zero]
  rw [Assembly.outside h]
  simp [tagAt,fault_at,h]

theorem energy (h : Λ ⊆ padded k) :
    total Λ (table k G K) =
      diagonal fun s => ((K*((code G Λ).read s).card : ℝ) : ℂ) := by
  rw [table,Assembly.decompose]
  simp_rw [each]
  rw [sum_diagonal]
  congr 1
  funext s
  rw [← sum_filter,sum_const,nsmul_eq_mul,← size h,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_comm]
  rfl

theorem priced (h : Λ ⊆ padded k) :
    Bicolor.coded (code G Λ) (total Λ (table k G K)) (Real.exp (-K)) :=
  Bicolor.cost_coded (energy h)

theorem clearing (j : IsCube Λ) (h : Λ ⊆ padded k) :
    Merge.Clearing (code (board k w g) Λ) budget := by
  obtain ⟨x,m,rfl⟩ := j
  exact fun _ i l _ a y _ t => clear h i l a y t

end Gibbs.Physical
