import Gibbs.Open3.Footprints
import Gibbs.Geometry.Decay

/-! # Charging a logarithmic coefficient near a defect -/
noncomputable section
open Finset Real
open scoped Classical
namespace Gibbs.Open3
variable {d : ℕ} {α : Type} {S T : Finset α} {m : α → ℕ}
  {f : α → Region d} {Λ X : Region d} {D : ℕ} {C a : ℝ} {w : α → ℝ}

def ReachesSet (f : α → Region d) (m : α → ℕ) (D : ℕ) (X : Region d) (t : α) :=
  ∃ x ∈ X, ∃ y ∈ f t, Near (D*m t) x y

def Toll (d D : ℕ) (C : ℝ) :=
  ∀ {X : Region d} (h : X.Nonempty) (Λ : Region d),
    ∑ y ∈ Λ, Gibbs.decay ((D:ℝ)+1)⁻¹ h y ≤ C * X.card

theorem toll (d D : ℕ) : ∃ C : ℝ, 0 < C ∧ Toll d D C :=
  decay_sum d (by positivity : 0 < ((D:ℝ)+1)⁻¹)

lemma price_site (p : 1 ≤ a) (h : X.Nonempty) {x y : Site d} {n : ℕ}
    (i : x ∈ X) (k : Near (D*n) x y) :
    1 ≤ Gibbs.decay ((D:ℝ)+1)⁻¹ h y * exp (a*n) := by
  have q := radius_le h i k
  have b : (Gibbs.radius h y : ℝ) ≤ (D:ℝ)*n := by exact_mod_cast q
  rw [Gibbs.decay,← exp_add,one_le_exp_iff,neg_mul,← sub_eq_neg_add,sub_nonneg,
    inv_mul_le_iff₀ (by positivity)]
  have u := le_mul_of_one_le_left (Nat.cast_nonneg n) p
  exact b.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) u
    (Nat.cast_nonneg _) (by positivity))

theorem Toll.near (c : Toll d D C) (p : 1 ≤ a) (v : ∀ t ∈ S, f t ⊆ Λ)
    (l : ∀ t ∈ S, 0 ≤ w t) (b : ∀ y ∈ Λ, ∑ t ∈ S with y ∈ f t, w t * exp (a*m t) ≤ 1)
    (u : T ⊆ S) (j : ∀ t ∈ T, ReachesSet f m D X t) :
    ∑ t ∈ T, w t ≤ C * X.card := by
  rcases X.eq_empty_or_nonempty with e|h
  · have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun x i => by
      obtain ⟨z,k,_⟩ := j x i
      simp [e] at k
    simp [e,t]
  apply le_trans _ (c h Λ)
  let b' := fun y t => if y ∈ f t then w t * exp (a*m t) else 0
  have r (y : Site d) (t) (i : t ∈ S) : 0 ≤ b' y t := by
    dsimp [b']
    split
    · exact mul_nonneg (l _ i) (exp_pos _).le
    exact le_rfl
  let u' := Gibbs.decay ((D:ℝ)+1)⁻¹ h
  have g (y) : 0 ≤ u' y := (exp_pos _).le
  calc
    _ ≤ ∑ t ∈ T, ∑ y ∈ Λ, u' y * b' y t := by
      refine sum_le_sum fun t i => ?_
      obtain ⟨x,e,y,k,z⟩ := j _ i
      have price := le_mul_of_one_le_right (l _ (u i)) (price_site p h e z)
      refine le_trans ?_ (single_le_sum (f := fun x => u' x * b' x t)
        (fun _ _ => mul_nonneg (g _) (r _ t (u i))) (v t (u i) k))
      change w t ≤ u' y * b' y t
      rw [show b' y t = w t * exp (a*m t) from if_pos k,mul_left_comm]
      exact price
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y i => ?_
      rw [← mul_sum]
      apply mul_le_of_le_one_right (g y)
      apply (sum_le_sum_of_subset_of_nonneg u (fun _ a _ => r y _ a)).trans
      simpa only [b',← sum_filter] using b y i

end Gibbs.Open3
