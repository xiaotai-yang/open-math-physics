import JointAreaLaws.Selectors

/-!
Matrix-unit expansion of a physical interaction. The exponential constant
depends only on the size of a fixed-radius ball and the local dimension.
-/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs CkgGap Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {D d k R : ℕ} {Λ : Box D d} {Z : Λ.Region}

def siteCost (D d R : ℕ) : ℝ := (d : ℝ) ^ ((2*R+1)^D) * d ^ ((2*R+1)^D)

theorem card_range (h : Λ.InRange Z R) : Z.card ≤ (2*R+1)^D := by
  rcases Z.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  · apply le_trans _ (Λ.ball_card x R)
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,h x hx y hy⟩

theorem basis_cost (hd : 1 ≤ d) (h : Λ.InRange Z R) :
    (Fintype.card (Λ.Basis Z × Λ.Basis Z) : ℝ) ≤ siteCost D d R := by
  have he := (Λ.basis_card Z).trans (Nat.pow_le_pow_right hd (card_range h))
  rw [Fintype.card_prod,siteCost]
  exact_mod_cast Nat.mul_le_mul he he

theorem supported_expansion {X : Op Λ.Config} (hs : Λ.Supported Z X) :
    ∃ L : Op (Λ.Basis Z), (∀ a b, ‖L a b‖ ≤ ‖X‖) ∧
      X = ∑ p : Λ.Basis Z × Λ.Basis Z, L p.1 p.2 • Λ.lift Z (Matrix.single p.1 p.2 1) := by
  obtain ⟨L,rfl⟩ := hs
  refine ⟨L,?_,?_⟩
  · intro a b
    let v : Λ.Basis Zᶜ := fun _ => 0
    have he := Gibbs.entry_le_norm (Λ.lift Z L) (Λ.split Z (a,v)) (Λ.split Z (b,v))
    simpa [lift,kroneckerMap_apply] using he
  · ext x y
    simp only [lift,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      kroneckerMap_apply,single_apply,Fintype.sum_prod_type]
    simp [ite_and,mul_ite,ite_mul]

theorem sum_charge {b : ℝ} (H : Λ.Local R b) (S : Λ.Region) (s : Finset Λ.Region)
    (touch : ∀ Z ∈ s, H.term Z ≠ 0 → ∃ x ∈ S, x ∈ Z) :
    ∑ Z ∈ s, ‖H.term Z‖ ≤ S.card*b := by
  calc
    _ ≤ ∑ Z ∈ s, ∑ x ∈ S, if x ∈ Z then ‖H.term Z‖ else 0 := by
      refine sum_le_sum fun Z hz => ?_
      by_cases he : H.term Z = 0
      · simp [he]
      obtain ⟨x,hx,hxz⟩ := touch Z hz he
      simpa only [if_pos hxz] using single_le_sum
        (f := fun y => if y ∈ Z then ‖H.term Z‖ else 0) (fun _ _ => by positivity) hx
    _ ≤ ∑ x ∈ S, b := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ s))
        fun _ _ _ => norm_nonneg _).trans (H.strength x)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

namespace Zones
variable (P : Λ.Zones k)

def Locality (R : ℕ) := ∀ x y, Λ.distance x y ≤ R → P.level x ≤ P.level y + 1

theorem adjacent (hl : P.Locality R) (hz : Λ.InRange Z R) : P.Adjacent Z := by
  rcases Z.eq_empty_or_nonempty with e|hne
  · exact ⟨0,by simp [e]⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image Z P.level hne
  refine ⟨⟨min (P.level x) k, min_lt_of_right_lt (Nat.lt_succ_self k)⟩,?_⟩
  intro y hy
  have := hm y hy
  have := hl y x (hz y hy x hx)
  have := P.upper y
  simp only
  omega

theorem unit_sum (hd : 1 ≤ d) (hl : P.Locality R) (hz : Λ.InRange Z R)
    {X : Op Λ.Config} (hs : Λ.Supported Z X) :
    Net.LocalSum (X.submatrix P.pack P.pack) (siteCost D d R * ‖X‖) := by
  obtain ⟨L,h,e⟩ := supported_expansion hs
  let f (p : Λ.Basis Z × Λ.Basis Z) :=
    L p.1 p.2 • (Λ.lift Z (Matrix.single p.1 p.2 1)).submatrix P.pack P.pack
  have he : X.submatrix P.pack P.pack = ∑ p, f p := by
    rw [e]
    ext i j
    simp [f,Matrix.sum_apply]
  rw [he]
  apply (Net.LocalSum.sum univ f (fun p => ‖X‖) (fun p _ =>
    (Net.LocalSum.single (P.link_unit p.1 p.2 (P.adjacent hl hz)) (L p.1 p.2)).mono (h _ _))).mono
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (basis_cost hd hz) (norm_nonneg _)

theorem perturbation {b : ℝ} (H : Λ.Local R b) (hd : 1 ≤ d) (hl : P.Locality R)
    (S : Λ.Region) (s : Finset Λ.Region)
    (touch : ∀ Z ∈ s, H.term Z ≠ 0 → ∃ x ∈ S, x ∈ Z) :
    let V := (∑ Z ∈ s, H.term Z).submatrix P.pack P.pack
    Net.LocalSum V (siteCost D d R * (S.card*b)) ∧ ‖V‖ ≤ S.card*b := by
  intro V
  have h := sum_charge H S s touch
  constructor
  · have he : V = ∑ Z ∈ s, (H.term Z).submatrix P.pack P.pack := by
      ext i j; simp [V,Matrix.sum_apply]
    rw [he]
    apply Net.LocalSum.mono (b := ∑ Z ∈ s, siteCost D d R * ‖H.term Z‖)
    · apply Net.LocalSum.sum
      intro Z _
      by_cases e : H.term Z = 0
      · rw [e,norm_zero,mul_zero,submatrix_zero]; exact .zero
      exact P.unit_sum hd hl (H.range Z e) (H.support Z)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (by unfold siteCost; positivity)
  · have he := sx_relabel 0 (∑ Z ∈ s, H.term Z) P.pack
    rw [sx_zero,sx_zero] at he
    exact (le_of_eq he).trans ((norm_sum_le _ _).trans h)

end Zones
end JointAreaLaws.Box
