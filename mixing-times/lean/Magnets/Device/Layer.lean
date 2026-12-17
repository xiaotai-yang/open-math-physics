import Magnets.Device.Product

/-! # A single parallel layer of disjoint gates -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}


structure Layer (S : Finset ι) (D : ι → Region d) (v : ι → Gate (Bits Λ)) : Prop where
  apart : Apart S D
  supp : ∀ i ∈ S, Supported (D i) (v i).val
  real : ∀ i ∈ S, Lee.Plain (v i).val

namespace Layer
variable (p : Layer S D₀ v₀)
include p

lemma sub (k : T₀ ⊆ S) : Layer T₀ D₀ v₀ :=
  ⟨p.apart.sub k,fun _ t => p.supp _ (k t),fun _ t => p.real _ (k t)⟩

lemma commute : (S : Set ι).Pairwise (Function.onFun Commute v₀) :=
  fun _ i _ j k => Subtype.ext (local_commute (p.supp _ i) (p.supp _ j) (p.apart _ i _ j k)).eq

def gate (p : Layer S D₀ v₀) := S.noncommProd v₀ p.commute

lemma plain : Lee.Plain p.gate.val :=
  noncommProd_induction S v₀ p.commute (fun v => Lee.Plain v.val)
    (fun _ _ h k => h.mul k) Lee.Plain.one p.real

lemma supports (s : ∀ i ∈ S, D₀ i ⊆ X) : Supported X p.gate.val :=
  noncommProd_induction S v₀ p.commute (fun v => Supported X v.val) (fun _ _ h k => h.mul k)
    (Supported.one _) (fun _ i => (p.supp _ i).weaken (s _ i))

lemma all : Supported (S.biUnion D₀) p.gate.val :=
  p.supports (fun _ i => subset_biUnion_of_mem _ i)

lemma divide [DecidableEq ι] (t : T₀ ⊆ S) :
    p.gate = (p.sub t).gate * (p.sub (sdiff_subset : S \ T₀ ⊆ S)).gate ∧
    p.gate = (p.sub (sdiff_subset : S \ T₀ ⊆ S)).gate * (p.sub t).gate := by
  have h : Disjoint T₀ (S \ T₀) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have j : T₀ ∪ (S \ T₀) = S := (union_comm ..).trans (sdiff_union_of_subset t)
  have e : S \ T₀ ∪ T₀ = S := sdiff_union_of_subset t
  constructor
  · have b := noncommProd_union_of_disjoint h v₀
      (p.sub (subset_of_eq j)).commute
    exact ((noncommProd_congr j (fun _ _ => rfl) _).symm).trans b
  have b := noncommProd_union_of_disjoint h.symm v₀
    (p.sub (subset_of_eq e)).commute
  exact ((noncommProd_congr e (fun _ _ => rfl) _).symm).trans b

lemma restrict (t : T₀ ⊆ S) (h : Supported I A)
    (k : ∀ i ∈ S, i ∉ T₀ → Disjoint (D₀ i) I) :
    turn p.gate A = turn (p.sub t).gate A := by
  classical
  rw [(p.divide t).1,turn_mul]
  have l := (p.sub (sdiff_subset : S \ T₀ ⊆ S)).all
  rw [turn_away l h ((disjoint_biUnion_left ..).mpr (fun _ i =>
    k _ (mem_sdiff.mp i).1 (mem_sdiff.mp i).2))]

lemma single (i : ι) (m : i ∈ S) (h : Supported (D₀ i) A) :
    turn p.gate A = turn (v₀ i) A := by
  classical
  have r := p.restrict (singleton_subset_iff.mpr m) h
    (fun _ j k => p.apart _ j _ m (mt mem_singleton.mpr k))
  simpa only [gate,noncommProd_singleton] using r

end Layer
end Chiral
end Magnets
