import Gibbs.Sweep.Cut
import Gibbs.Separation.Boundary

/-! # Changing the outer radius by a fixed factor preserves mean agreement -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Crossing Filter

lemma small_mean (k : MeanAgreement F) (R a ℓ : ℕ) (p : 0 < θ) :
    ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ I ⊆ H.sites, I.Nonempty → Small I (a*r) →
    ∀ E : Exterior H.sites (hood H.sites I (buffer R*r)),
    ∑ x ∈ level H.sites I R r r, discrepancy ℓ (changed H E) H.target x ≤ θ*r^2 := by
  have b : 0 < buffer R := (by omega : 0 < 4).trans_le (buffer_ge R)
  obtain ⟨N,g⟩ := eventually_atTop.1 (k a ℓ (θ/(buffer R:ℝ)^2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with r v H m I i n s E
  have a₁ := Nat.le_mul_of_pos_left r b
  have s' : Small I (a*(buffer R*r)) :=
    fun _ u _ l => (s _ u _ l).mono (Nat.mul_le_mul_left _ a₁)
  have y := g _ (v.trans a₁) H m I i n s' E
  apply (sum_le_sum_of_subset_of_nonneg (half H.sites I R r)
    (fun x _ _ => discrepancy_nonneg ℓ (changed H E) H.target x)).trans
  apply y.trans_eq
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- Large radii need only the single discrepancy bound on the one patch
size fixed by the geometric construction. -/
theorem layouts (g : MeanAgreement F) (m : Gibbs.Bounds F R J)
    (a : ℕ) (t : Packing R w b N L p) (h : Allow R (area a R) τ η δ p θ)
    (k : Blocks R w a J θ) (v : R ≤ w) (j : 0 < η) (i : 0 < δ) (z : τ ≤ 1) :
    ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ I ⊆ H.sites, I.Nonempty → Small I (a*r) →
    ∀ E : Exterior H.sites (hood H.sites I (buffer R*r)),
    Cut H I R r (factor R w) b N L (area a R) τ η δ E := by
  let l := Screen.radius (factor R w) b L
  filter_upwards [small_mean g R a l h.small,eventually_gt_atTop 0,
    eventually_ge_atTop w,eventually_ge_atTop L,eventually_ge_atTop l]
    with r y x d e u H b' I s n i' E
  exact cut t h k v j i z (m.range H b') (m.incident H b') x d e u n i' E (y H b' I s n i' E)

end Gibbs.Sweep
