import JointAreaLaws.Average
import JointAreaLaws.MoveCut

/-! Construct 8u slabs for a general region. The smoothing length is
16Ru. Distances and boundary edges are always those of the original box. -/
noncomputable section
namespace JointAreaLaws.Box
open Finset Real

variable {D d R k : ℕ} (Λ : Box D d)

theorem edge_direction {x y : Λ.Point} (hd : Λ.distance x y = 1) :
    ∃ i, Λ.shift i x = y ∨ Λ.shift i y = x := by
  have he : x ≠ y := by rintro rfl; simp at hd
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact he (funext h)
  have h₁ := Λ.coord_le x y i
  have h₂ : Nat.dist (x i).val (y i).val = 1 := by
    have : (x i).val ≠ (y i).val := fun e => hi (Fin.ext e)
    unfold Nat.dist at *
    omega
  have h₃ (j : Fin D) (hj : j ≠ i) : x j = y j := by
    have h := hd
    rw [distance,← add_sum_erase _ _ (mem_univ i),h₂] at h
    have h' := single_le_sum (f := fun t => Nat.dist (x t).val (y t).val)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
    dsimp only at h'
    exact Fin.ext (Nat.eq_of_dist_eq_zero (by omega))
  have step (a b : Λ.Point) (ha : (a i).val + 1 = (b i).val)
      (h : ∀ j, j ≠ i → a j = b j) : Λ.shift i a = b := by
    funext j
    by_cases e : j = i
    · subst j
      rw [shift_here]
      exact Fin.ext ((coe_finRotate_of_ne_last (show a i ≠ Fin.last _ from by
        intro he; rw [he, Fin.val_last] at ha; omega)).trans ha)
    rw [shift_away _ e, h j e]
  refine ⟨i,?_⟩
  unfold Nat.dist at h₂
  by_cases h : (x i).val < (y i).val
  · exact Or.inl (step x y (by omega) h₃)
  · exact Or.inr (step y x (by omega) fun j hj => (h₃ j hj).symm)

theorem gradient {m : ℕ} {g : Λ.Point → ℝ}
    (h : ∀ i, ∀ x, |g (Λ.shift i x) - g x| ≤ 1/m) (x y : Λ.Point) :
    |g x - g y| ≤ Λ.distance x y / (m:ℝ) := by
  induction he : Λ.distance x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases e : x = y
    · rw [e,sub_self,abs_zero]; positivity
    obtain ⟨z,hz,hd⟩ := Λ.step_towards e
    obtain ⟨i,hi⟩ := Λ.edge_direction hz
    have h' : |g x - g z| ≤ 1/m := by
      rcases hi with hi|hi
      · rw [← hi,abs_sub_comm]; exact h _ _
      · rw [← hi]; exact h _ _
    have hlow := ih (Λ.distance z y) (by omega) z rfl
    apply (abs_sub_le _ (g z) _).trans
    apply (add_le_add h' hlow).trans_eq
    rw [show n = Λ.distance z y + 1 by omega,Nat.cast_add,Nat.cast_one,add_div,add_comm]

namespace Zones
variable {Λ}

def errors (P : Λ.Zones k) (A : Λ.Region) : Λ.Region := (A \ P.L) ∪ (Aᶜ \ P.R)

theorem errors_card (P : Λ.Zones k) (A : Λ.Region) : (P.errors A).card = P.mistakes A := by
  rw [errors,mistakes,card_union_of_disjoint]
  exact disjoint_left.mpr fun i h h' =>
    (mem_compl.mp (mem_sdiff.mp h').1) (mem_sdiff.mp h).1

theorem touches (P : Λ.Zones k) (A : Λ.Region) (hk : 0 < k) (hl : P.Locality R)
    (Z : Λ.Region) (hz : Λ.InRange Z R) (h₁ : ¬ Z ⊆ P.L) (h₂ : ¬ Z ⊆ P.R) :
    ∃ x ∈ P.errors A, x ∈ Z := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h₁
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h₂
  by_contra! h
  have hr : x ∈ P.R := by
    by_contra e
    exact h x (by by_cases a : x ∈ A <;> simp [errors,a,hx',e]) hx
  have hp : y ∈ P.L := by
    by_contra e
    exact h y (by by_cases a : y ∈ A <;> simp [errors,a,hy',e]) hy
  have he := hl x y (hz x hx y hy)
  rw [P.mem.mp hr, P.mem.mp hp] at he
  omega

end Zones

def geometryCost (D R : ℕ) : ℝ := 192 * D * R

theorem smooth_zones (A : Λ.Region) {u : ℕ} (hu : 0 < u) (hr : 1 ≤ R) :
    ∃ P : Λ.Zones (8*u), P.Locality R ∧
      (P.mistakes A : ℝ) ≤ geometryCost D R * u * Λ.boundary A := by
  let m := 16*R*u
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨g,_,hc,he⟩ := Λ.smooth_axes A hm univ
  rw [card_univ,Fintype.card_fin] at he
  let f (x : Λ.Point) := 16*(u:ℝ)*(g x - 1/4)
  let P : Λ.Zones (8*u) := ⟨fun i => min ⌈f i⌉₊ (8*u+1), fun _ => min_le_right _ _⟩
  refine ⟨P,?_,?_⟩
  · intro x y hdist
    have hle := (le_abs_self (g x - g y)).trans
      (Λ.gradient (m := m) (fun i => hc i (mem_univ _)) x y)
    have h : f x ≤ f y + 1 := by
      have hm' : (m:ℝ) = 16*R*u := by unfold m; push_cast; rfl
      have hd := (div_le_div_of_nonneg_right
        (show (Λ.distance x y : ℝ) ≤ R by exact_mod_cast hdist) (Nat.cast_nonneg m))
      have hv := (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp (hle.trans hd)
      rw [hm'] at hv
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<R by positivity)
      unfold f
      linarith
    have hh : ⌈f x⌉₊ ≤ ⌈f y⌉₊ + 1 := by
      rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
      linarith [Nat.le_ceil (f y)]
    change min ⌈f x⌉₊ _ ≤ min ⌈f y⌉₊ _ + 1
    omega
  · have hlo (x : Λ.Point) (hx : x ∈ P.errors A) :
        (1:ℝ)/4 ≤ |g x - Λ.light A x| := by
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨ha,hx⟩ := mem_sdiff.mp hx
        have hp : f x > 0 := by
          by_contra! hf
          apply hx
          exact P.mem.mpr (by simp [P,Nat.ceil_eq_zero.mpr hf])
        have hpos : 0 < g x - 1/4 := pos_of_mul_pos_right hp (by positivity)
        rw [light,if_pos ha,sub_zero]
        exact le_trans (by linarith) (le_abs_self _)
      · obtain ⟨ha,hx⟩ := mem_sdiff.mp hx
        have hmin : min ⌈f x⌉₊ (8*u+1) ≠ 8*u+1 := fun h => hx (P.mem.mpr h)
        have hle : ⌈f x⌉₊ ≤ 8*u := by omega
        have ht := Nat.ceil_le.mp hle
        push_cast at ht
        have hv : g x ≤ 3/4 := by
          apply le_of_mul_le_mul_left _ (show (0:ℝ) < u by positivity)
          unfold f at ht
          linarith
        rw [light,if_neg (mem_compl.mp ha)]
        exact le_trans (by linarith) (neg_le_abs _)
    have ht := (sum_le_sum hlo).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => abs_nonneg _)).trans he)
    rw [sum_const,nsmul_eq_mul,Zones.errors_card] at ht
    unfold m at ht
    push_cast at ht
    unfold geometryCost
    linarith

end JointAreaLaws.Box
