import Gibbs.Open3.Collect

/-!
# Exact resolution of a path tube

The full sum of ordinary flags, with either choice of cap orientation,
is expressed in terms of the two controlled sums. P may be one of many
paths. Only the restriction of the field sites to Ω enters the identity.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
variable {M : Sensor Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ} {b : Bits Λ}
namespace Tube

def ordinary (Z : Code Λ) (R c n : ℕ) (D G Ω : Region d) (p : Site d → ℂ)
    (γ : ℝ) (μ : ℂ) (M : Sensor Λ) (b : Bits Λ) :=
  Dilute.Z ((normal Z R c n D G p γ μ b).weight (shifted M b)) (flags Ω)

def auxiliary (ε : Bool) (Z : Code Λ) (x : Site d) (b : Bits Λ)
    (R c n : ℕ) (D P Ω : Region d) (p : Site d → ℂ) (μ : ℂ) (M : Sensor Λ) :=
  Dilute.Z ((bias ε Z x b R c n D P p μ).weight M) (flags Ω)

lemma resolution_one (h : ∀ v, Z.read v = ∅ → character P v = 1) (j : character P b = -1)
    (e : x ∈ Z.read b) (r : x ∉ F) (l : μ ≠ 0) (w : Bits Λ → ℂ) :
    let u := fee Z R c n D p F
    let A := priced false Z R c n D P p F * integral (relax Z x b) F P w μ
    let B := priced true Z R c n D P p F * integral (relax Z x b) F P w μ⁻¹
    u * opposite Z F P (zeros Λ) w μ = A + μ^P.card * B ∧
    u * opposite Z F P b w μ = A - μ^P.card * B := by
  simp only [opposite_zero,priced,if_true,Bool.false_eq_true,if_false,signedFee]
  by_cases i : fee Z R c n D p F = 0
  · simp [i]
  have v := normalized h (fee_open i).2.read j e r l w
  rw [v.1,v.2]
  constructor <;> ring

lemma resolve (h : ∀ v, Z.read v = ∅ → character P v = 1) (j : character P b = -1)
    (e : x ∈ Z.read b) (r : x ∉ Ω) (l : μ ≠ 0) (f : (γ:ℂ) ≠ 1)
    (g : Ω ∩ G = P) (M : Sensor Λ) (R c n : ℕ) (D : Region d) (p : Site d → ℂ) :
    let A := auxiliary false Z x b R c n D P Ω p μ M
    let B := auxiliary true Z x b R c n D P Ω p μ⁻¹ M
    (1-(γ:ℂ))^P.card * ordinary Z R c n D G Ω p γ μ M (zeros Λ) =
      A + μ^P.card * B ∧
    (1-(γ:ℂ))^P.card * ordinary Z R c n D G Ω p γ μ M b =
      A - μ^P.card * B := by
  have i : P ⊆ Ω := g ▸ inter_subset_left
  have q : Ω \ G = Ω \ P := by rw [← g]; ext; simp only [mem_sdiff,mem_inter]; tauto
  have z (v : Bits Λ) :
      (1-(γ:ℂ))^P.card * ordinary Z R c n D G Ω p γ μ M v =
      ∑ F ∈ (Ω \ P).powerset, ∑ T ∈ Ω.powerset,
        fee Z R c n D p F * opposite Z F P v (M T) μ := by
    unfold ordinary
    have a := collect_normal (Ω := Ω) (P := G) (Z := Z) (D := D) (M := M)
      (b := v) (R := R) (c := c) (n := n) (p := p) (μ := μ) f
    rwa [q,g] at a
  have o (F) (v : F ∈ (Ω \ P).powerset) : x ∉ F :=
    fun w => r (mem_sdiff.mp (mem_powerset.mp v w)).1
  dsimp only [auxiliary]
  rw [z,z,collect_bias i,collect_bias i,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  constructor
  · refine sum_congr rfl fun F v => ?_
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun T _ => (resolution_one (R := R) (c := c) (n := n)
      (D := D) (p := p) h j e (o F v) l (M T)).1
  refine sum_congr rfl fun F v => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun T _ => (resolution_one (R := R) (c := c) (n := n)
    (D := D) (p := p) h j e (o F v) l (M T)).2

end Tube
end Gibbs.Open3
