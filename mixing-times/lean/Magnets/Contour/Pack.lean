import Magnets.Contour.Congestion
import Magnets.Contour.Count

/-! # Decomposing a spin wall into disjoint minimal cuts -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

variable {S₀ Γ Δ : Finset (Finset (Edge d))}

def price (d n k : ℕ) := min (2*d*(n+1)*k) (k^d)

lemma charge (u : 2 ≤ d) (a : Site d) (n : ℕ) (σ : Site d → Bool) :
    minority (cube a n) σ ≤ price d n (walls (cube a n) σ).card :=
  le_min (linear a n σ) (polynomial u a n σ)

open Classical in
def pool (Λ : Region d) := (axial Λ).powerset.filter (Minimal Λ)

lemma in_pool : C ∈ pool Λ ↔ Minimal Λ C := by
  classical
  exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mpr h.sub,h⟩⟩

def Pack (Γ : Finset (Finset (Edge d))) :=
  (Γ : Set (Finset (Edge d))).PairwiseDisjoint id

def cover (Γ : Finset (Finset (Edge d))) := Γ.biUnion id

lemma Pack.sub (p : Pack Γ) (v : Δ ⊆ Γ) : Pack Δ :=
  fun _ m _ n t => p (v m) (v n) t

lemma cover_sub (v : Δ ⊆ Γ) : cover Δ ⊆ cover Γ :=
  biUnion_subset_biUnion_of_subset_left _ v

lemma full_sub (v : Γ ⊆ pool Λ) : cover Γ ⊆ axial Λ :=
  biUnion_subset.mpr fun _ m => (in_pool.mp (v m)).sub

theorem decompose (u : 2 ≤ d) (a : Site d) (n : ℕ) (σ : Site d → Bool) :
    ∃ Γ ⊆ pool (cube a n), Pack Γ ∧ cover Γ = walls (cube a n) σ ∧
      minority (cube a n) σ ≤ ∑ C ∈ Γ, price d n C.card := by
  generalize q : walls (cube a n) σ = M
  induction M using Finset.strongInductionOn generalizing σ with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with rfl|h
    · refine ⟨∅,empty_subset _,by simp [Pack],by simp [cover],?_⟩
      have e := linear a n σ
      simpa [q] using e
    obtain ⟨C,m,p⟩ := minimal_subset (show (walls (cube a n) σ).Nonempty from q.symm ▸ h)
    have z := m.trans q.le
    obtain ⟨τ,t⟩ := p.2.1
    have r := difference (t.le.trans m)
    rw [q,t] at r
    obtain ⟨Γ,g,s,e,b⟩ := ih _ (sdiff_ssubset z p.1) (toggle σ τ) r
    unfold cover at e
    have l : Disjoint C (Γ.biUnion id) := by rw [e];exact sdiff_disjoint.symm
    have v : C ∉ Γ := by
      intro k
      obtain ⟨i,j⟩ := p.1
      exact disjoint_left.mp l j (mem_biUnion.mpr ⟨C,k,j⟩)
    refine ⟨insert C Γ,insert_subset (in_pool.mpr p) g,?_,?_,?_⟩
    · unfold Pack
      rw [coe_insert]
      exact (Set.pairwiseDisjoint_insert_of_notMem v).mpr ⟨s,(disjoint_biUnion_right ..).mp l⟩
    · rw [cover,biUnion_insert,id,e,union_sdiff_of_subset z]
    rw [sum_insert v,←t]
    exact (minority_sub _ _ _).trans (Nat.add_le_add (charge u a n τ) b)

end Contour
end Magnets
