import Magnets.Array.Norm

/-! # Gauge-independent error bounds for the actual large circuit -/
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
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

open Dress
variable {u₀ : Edge d → Gate (Bits Λ)}


def localSeries (Q : Region d) (D : Site d → Op (Bits Λ)) (V W : Edge d → Op (Bits Λ))
    (δ : ℝ) (x : Site d) := series (D x) (share Q V x) (share Q W x) δ

def difference (Q : Region d) (D : Site d → Op (Bits Λ)) (V W C : Edge d → Op (Bits Λ))
    (δ : ℝ) (u : Gate (Bits Λ)) (x : Site d) :=
  residual u (D x) (share Q V x) (share Q W x) (share Q price x) (share Q C x) δ

def magnify (a : ℝ) (h : Site d → Op (Bits Λ)) (x : Site d) :=
  (↑(a^2):ℂ) • h x

lemma magnify_sum (a : ℝ) (h : Site d → Op (Bits Λ)) (I : Region d) :
    onsiteSum (magnify a h) I = (↑(a^2):ℂ) • onsiteSum h I := by
  rw [onsiteSum,onsiteSum,Finset.smul_sum];rfl

lemma magnify_positive (g : Supply c X h) (a : ℝ) : Supply c X (magnify a h) := by
  obtain ⟨ρ,t⟩ := g.ground
  exact ⟨fun _ i => (g.pos _ i).smul (by exact_mod_cast sq_nonneg a),
    fun _ i => (g.supp _ i).scale _,ρ,fun x i => by rw [magnify,avg_scale,t _ i,mul_zero]⟩

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
include sys

lemma supported (k : x ∈ Q) (δ : ℝ) :
    Supported (c.blocks (patch Q 1 x)) (localSeries Q D₁ V₁ V₂ δ x) :=
  (((sys.localD k).weaken (c.of_mem (center k))).add
    ((share_local (fun _ t => (sys.first.supp _ t).weaken inter_subset_left)).scale _)).add
    ((share_local (fun _ t => (sys.second.supp _ t).weaken inter_subset_left)).scale _)

lemma near_error (k : x ∈ Q) (δ : ℝ) (g : Circuit c X (depth d) u) :
    Supported (c.blocks (patch Q (rangeCap d) x)) (difference Q D₁ V₁ V₂ C₀ δ u x) := by
  have i := (g.spread patch_sub (sys.supported k δ)).weaken (c.mono (double_hood le_rfl))
  have e : Supported (c.blocks (patch Q 1 x)) (share Q price x) :=
    share_local (fun _ _ => (Supported.one _).scale _)
  exact (i.sub ((sys.localD k).weaken (c.of_mem (center k)))).sub
    (((e.scale _).add ((share_local sys.loc).scale _)).weaken
      (c.mono (hood_mono (Nat.le_add_right _ _))))

lemma errors (o : 0 ≤ δ) (l : δ ≤ 1) (w : 0 < a)
    (g : Sweep c X (derivative P V₁) (axial Q) δ (exp m) (depth d) u) :
    ErrorTerms c (magnify a D₁) (magnify a (difference Q D₁ V₁ V₂ C₀ δ u))
      (rangeCap d) (budget (common d m) δ a) := by
  refine ⟨fun x k => (sys.near_error k δ g.cir).scale _,?_⟩
  intro x k
  obtain ⟨E,i,h,r,v,y,t⟩ := g.effect _ k _ _ (sys.supported k δ)
  obtain ⟨Z,p,z⟩ := patch_gap sys.gap (fun _ j => sys.localP j)
    (patch_sub (r:=rangeCap d) (x:=x))
  have q : Window Q x E (patch Q (rangeCap d) x) P Z :=
    ⟨center k,patch_sub,fun _ w => h _ (touch_iff.mp w).1 (touch_iff.mp w).2,
      i,r,z,p.proj.herm⟩
  rw [magnify_sum,magnify,difference,Dress.residual]
  unfold localSeries at t
  rw [t]
  exact estimate (sys.algebra q p.proj) (sys.sizes q p.proj o l y) p w

end System
end ArrayModel
end Chiral
end Magnets
