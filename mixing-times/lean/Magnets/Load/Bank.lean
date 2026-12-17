import Magnets.Load.Bundles

/-! # Simultaneously decoding a family of disjoint chains -/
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

structure Bank (c : Cells Λ Q) (S : Finset Λ) (U : Λ → Finset Λ)
    (L : Λ → Op (Bits Λ)) (v : Λ → Gate (Bits Λ)) (H P : Λ → Op (Bits Λ)) : Prop
    extends Bundles c S U where
  sprouts : ∀ i ∈ S, Sprout i (U i) (L i)
  decoded : ∀ i ∈ S, Decoder i (U i) (L i) (v i) (H i) (P i)

lemma install_all (p : Bundles c S U₀) (h : ∀ i ∈ S, Sprout i (U₀ i) (L₁ i)) :
    ∃ v H P, Bank c S U₀ L₁ v H P := by
  have t (i) (k : i ∈ S) := (h i k).install
  choose! v H P f using t
  exact ⟨v,H,P,p,h,f⟩

namespace Bank
variable (p : Bank c S U₀ L₁ v₁ H₁ P₁)
include p

lemma layer : Layer S (fun i => names (U₀ i)) v₁ :=
  ⟨p.apart,fun _ t => (p.decoded _ t).support,fun _ t => (p.decoded _ t).real⟩

lemma penalties :
    Penalties c S (home c) (live c (expand S U₀) \ live c S)
      (fun i => names (U₀ i)) H₁ P₁ := by
  refine ⟨p.maps,p.apart,fun _ _ => names_sub _,fun _ j =>
    (p.decoded _ j).fresh.weaken sdiff_subset,fun _ j => (p.decoded _ j).loc,?_,
    fun _ j => (p.decoded _ j).gap,fun _ j => (p.decoded _ j).ground⟩
  exact fun _ j => (p.decoded _ j).fresh.weaken
    (subset_inter (sdiff_subset.trans (p.grouped j)) (p.unused j))

lemma circuit (r : ℕ) : Circuit c (live c (expand S U₀)) r p.layer.gate := by
  refine p.layer.circuit p.placed.live (fun _ j =>
    (names_mono (expanded j)).trans subset_union_right) ?_
  intro i m x k t
  have g := c.owner (p.maps _ m) k (fun d => t (d.mono_left (p.grouped m)))
  rw [←g]
  exact p.inside m (center (p.maps _ m))

lemma turn_all (a : ℝ) :
    turn p.layer.gate ((a:ℂ) • ∑ i ∈ S, L₁ i) =
      onsiteSum (groupAt S (home c) (fun i => (a:ℂ) • H₁ i)) Q := by
  rw [regroup_all p.maps,map_smul,map_sum,Finset.smul_sum]
  exact sum_congr rfl fun i k => congrArg ((a:ℂ) • ·)
    ((p.layer.single i k (p.sprouts i k).localize).trans (p.decoded i k).decoded)

lemma lift_site (t : i ∈ S) (g : j ∈ U₀ i) :
    ∃ w : ℝ, |w| ≤ 3 ∧ ∀ a : Axis,
      P₁ i * ((w:ℂ) • turn p.layer.gate (onsite Λ (j,a))) * P₁ i =
        P₁ i * onsite Λ (i,a) * P₁ i := by
  obtain ⟨w,v,q⟩ := (p.decoded _ t).read _ g
  exact ⟨w,v,fun a => by
    rw [p.layer.single i t (Supported.onsite j (named g) a)]
    exact q a⟩

end Bank
end Chiral
end Magnets
