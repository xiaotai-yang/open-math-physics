import Magnets.Contour.Sign

/-! # A coordinate path crosses a wall whenever its endpoints differ -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def Inline (i : Fin d) (x y : Site d) := ∀ j, j ≠ i → x j = y j

lemma climb (u : y ∈ cube a n) (h : z ∈ cube a n) (v : Inline i x y)
    (w : Inline i x z) (m : y i ≤ z i) (k : σ y ≠ σ z) :
    ∃ e ∈ walls (cube a n) σ, Inline i x e.1 := by
  suffices ∀ r : ℕ, ∀ y ∈ cube a n, Inline i x y → y i ≤ z i → z i ≤ y i + r →
      σ y ≠ σ z → ∃ e ∈ walls (cube a n) σ, Inline i x e.1 from
    this (z i - y i).toNat y u v m (by omega) k
  intro r
  induction r with
  | zero =>
    intro y _ v' p l b
    have : y = z := by
      funext j
      by_cases j' : j = i
      · subst j;omega
      exact (v' j j').symm.trans (w j j')
    exact (b (congrArg σ this)).elim
  | succ r ih =>
    intro y g v' p l b
    rcases p.eq_or_lt with e|e
    · have : y = z := by
        funext j
        by_cases j' : j = i
        · subst j;exact e
        exact (v' j j').symm.trans (w j j')
      exact (b (congrArg σ this)).elim
    have s : step y i ∈ cube a n := by
      refine mem_cube.mpr fun j => ?_
      have a₀ := mem_cube.mp g j
      have a₁ := mem_cube.mp h j
      unfold step
      split <;> subst_vars <;> omega
    by_cases t : σ y = σ (step y i)
    · apply ih _ s (fun j r => by rw [step,if_neg (Ne.symm r),add_zero];exact v' j r)
      · simp [step];omega
      · simp [step];omega
      rw [← t];exact b
    exact ⟨(y,step y i),mem_walls.mpr ⟨mem_axial.mpr ⟨⟨g,s⟩,i,rfl⟩,t⟩,v'⟩

def mix (x y : Site d) (r : ℕ) : Site d := fun j => if j.val < r then y j else x j

lemma mix_in (u : x ∈ cube a n) (h : y ∈ cube a n) (r : ℕ) :
    mix x y r ∈ cube a n := by
  refine mem_cube.mpr fun j => ?_
  unfold mix
  split
  · exact mem_cube.mp h j
  exact mem_cube.mp u j

lemma route_change (h : σ x ≠ σ y) :
    ∃ i : Fin d, σ (mix x y i.val) ≠ σ (mix x y (i.val+1)) := by
  by_contra! s
  have k : ∀ r, r ≤ d → σ (mix x y r) = σ x := by
    intro r
    induction r with
    | zero => exact fun _ => congrArg σ (funext fun j => if_neg (Nat.not_lt_zero _))
    | succ r ih =>
      intro m
      exact (s ⟨r,m⟩).symm.trans (ih (by omega))
  exact h ((k d le_rfl).symm.trans (congrArg σ (funext fun j => if_pos j.isLt)))

lemma route (u : x ∈ cube a n) (h : y ∈ cube a n) (p : σ x ≠ σ y) :
    ∃ (i : Fin d) (e : Edge d), e ∈ walls (cube a n) σ ∧
      Inline i (mix x y i.val) e.1 := by
  obtain ⟨i,k⟩ := route_change p
  have v : Inline i (mix x y i.val) (mix x y (i.val+1)) := by
    intro j t
    rw [mix,mix]
    split_ifs <;> first | rfl | omega
  have w : Inline i (mix x y i.val) (mix x y i.val) := fun _ _ => rfl
  refine ⟨i,?_⟩
  rcases le_total ((mix x y i.val) i) ((mix x y (i.val+1)) i) with j|j
  · exact climb (mix_in u h _) (mix_in u h _) w v j k
  exact climb (mix_in u h _) (mix_in u h _) v w j (Ne.symm k)

end Contour
end Magnets
