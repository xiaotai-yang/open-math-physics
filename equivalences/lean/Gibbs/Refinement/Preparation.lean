import Gibbs.Refinement.Truncation

/-! # An exact, quasi-local preparation from a single test -/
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
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

open Filter Topology
variable {K : ℝ} {U : ℕ → Op (D.V Λ)} {W : Op (D.V Λ)}
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {A : Op μ} {i : I ⊆ Λ}

lemma locality (d : ℕ) (p : 0 < s) (v : K ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : Layout d) (Λ : Region d)
      (U : ℕ → Op (D.V Λ)) (W : Op (D.V Λ)), Cascade D Λ s K U →
      Tendsto U atTop (𝓝 W) → QuasiLocal D (Λ := Λ) W C c := by
  obtain ⟨C,c,y,t,g⟩ := between d p v
  refine ⟨C,c,y,t,?_⟩
  intro D Λ U W h b r
  rcases g r with l|⟨n,k,j⟩
  · have u := unitary_limit b (fun n => (h.range n).unit)
    exact ⟨1,widen (Range.identity _ _) (Nat.zero_le _), small_radius u l⟩
  exact ⟨U n,widen (h.range n) k, h.truncates b j⟩

lemma Track.cascade {U : ℕ → Op (Block H × G.V H.sites)}
    (h : Track H w s K U) : Cascade ((Layout.data d).pair G) H.sites s K U :=
  ⟨h.start,h.pos,h.cap,fun n => (h.good n).range,h.step⟩

/-- The exact preparation on a fixed number of qubits per site. -/
def Prepares (H : Sample d) (C c : ℝ) :=
  ∃ W, Exact H (origin d) W ∧
    QuasiLocal ((Layout.data d).pair (gear d).layout) (Λ := H.sites) W C c

theorem preparation (d R : ℕ) (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ s ≥ N,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ F : Family d, Bounds F R J →
        BoundaryAt F (input d) s ε → ∀ H ∈ F, Prepares H C c := by
  obtain ⟨K,N,u,v,y,t,a⟩ := stages d R p
  refine ⟨N,rate K 0,y,t,rate_pos u 0,fun s j => ?_⟩
  have e := lt_of_lt_of_le y j
  obtain ⟨C,c,k,l,b⟩ := locality d e v
  refine ⟨C,c,k,l,?_⟩
  intro F g r H m
  obtain ⟨U,h⟩ := (a s j F g r).track e u v m
  obtain ⟨W,z,q⟩ := h.exists_exact
  exact ⟨W,z,b _ _ _ _ h.cascade q⟩

theorem _root_.Gibbs.Qualitative.exact_preparation (q : Qualitative F) (b : Regular F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ H ∈ F, Prepares H C c := by
  obtain ⟨R,J,g⟩ := b
  obtain ⟨N,ε,_,_,t,a⟩ := preparation d R g.nonneg
  obtain ⟨s,j,k⟩ := q.witness (input d) N t
  obtain ⟨C,c,y,v,h⟩ := a s j
  exact ⟨C,c,y,v,h F g k⟩

end Refinement
end Gibbs
