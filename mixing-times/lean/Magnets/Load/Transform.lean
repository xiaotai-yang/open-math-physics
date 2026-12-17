import Magnets.Load.Patch

/-! # One physical layer replaces every active exchange by a new contact -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

variable {U₀ U₁ : Λ → Finset Λ} {L₁ H₁ P₁ : Λ → Op (Bits Λ)}
  {v₁ : Λ → Gate (Bits Λ)} {i₁ j₁ : Λ}

namespace Bank
variable (p : Bank c S U₀ L₁ v₁ H₁ P₁)
include p

lemma transform (g : Respects S G) (t : Reaches U₀ G G₁)
    (a₀ : 0 < a) (o : 0 ≤ ε) (w : 60*b ≤ ε*a) (y : Stock c G r b A) :
    ∃ B, Stock c G₁ r (9*b) B ∧
      Step c (live c S) (live c (expand S U₀)) A
        (B + (↑(a^2):ℂ) • ∑ i ∈ S, L₁ i) r ε := by
  obtain ⟨f,rfl,d⟩ := y
  have j (x) (k : x ∈ Q) := p.patch g t patch_sub a₀ o w (d _ k)
  choose! l v q using j
  let R' := fun x => turn p.layer.gate (l x) - f x
  have s : ErrorTerms c (fuel S c H₁ a) R' r ε := by
    refine ⟨fun x i => ?_,q⟩
    exact (((p.circuit 0).spread patch_sub (v _ i).support).weaken
      (c.mono (double_hood (by omega : r + 0 ≤ r)))).sub (d _ i).support
  refine ⟨_,⟨l,rfl,v⟩,live_mono c p.sub,o,p.layer.gate,fuel S c H₁ a,R',0,
    p.circuit r,p.penalties.supply (sq_nonneg a),s,?_⟩
  have h : onsiteSum R' Q = turn p.layer.gate (onsiteSum l Q) - onsiteSum f Q := by
    rw [onsite_turn]
    simp only [R',onsiteSum,sum_sub_distrib,Function.comp_apply]
  rw [map_add,p.turn_all,h,zero_smul,zero_add]
  unfold fuel
  abel

end Bank

theorem sprout_step (p : Bundles c S U₀) (h : ∀ i ∈ S, Sprout i (U₀ i) (L₁ i))
    (g : Respects S G) (t : Reaches U₀ G G₁)
    (a₀ : 0 < a) (o : 0 ≤ ε) (w : 60*b ≤ ε*a) (y : Stock c G r b A) :
    ∃ B, Stock c G₁ r (9*b) B ∧
      Step c (live c S) (live c (expand S U₀)) A
        (B + (↑(a^2):ℂ) • ∑ i ∈ S, L₁ i) r ε := by
  obtain ⟨_,_,_,q⟩ := install_all p h
  exact q.transform g t a₀ o w y

end Chiral
end Magnets
