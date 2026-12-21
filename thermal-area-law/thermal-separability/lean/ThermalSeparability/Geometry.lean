import ThermalSeparability.Geometry.Fibers

/-! Lemma 3 with the integer levels, the explicit polynomial, and both
orientations. The length in `Strip` is the number of intervening levels. -/
namespace ThermalSeparability
open JointAreaLaws Finset

def prefactor (D T : ℕ) : ℕ := 2 + (2*T+1)^D

def width (D T a : ℕ) := prefactor D T * a^(2*D+1)

variable {D d r T : ℕ} {Λ : Box D d} {A C : Λ.Region}

theorem dim_pos (dis : Disjoint A C) (gap : Λ.Gap A C r) : 0 < D := by
  obtain ⟨i,_⟩ := long_axis (a := 0) gap (by simpa using gap_pos dis gap)
  exact Nat.zero_lt_of_lt i.isLt

theorem short_width {a : ℕ} (ha : 1 ≤ a) (hr : r ≤ T*a^2) :
    a*(2*r+1)^D ≤ width D T a := by
  have ha' : 1 ≤ a^2 := Nat.one_le_pow _ _ ha
  have hh : 2*r+1 ≤ (2*T+1)*a^2 := by nlinarith
  calc
    _ ≤ a * ((2*T+1)*a^2)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = (2*T+1)^D * a^(2*D+1) := by rw [mul_pow,pow_succ a (2*D),pow_mul a 2 D]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem thin_width {a : ℕ} (ha : 1 ≤ a) (hD : 1 ≤ D) :
    a*(a*2) ≤ width D T a := by
  rw [show a*(a*2) = 2*a^2 by ring]
  exact Nat.mul_le_mul (Nat.le_add_right 2 _) (Nat.pow_le_pow_right ha (by omega))

theorem strip_from (hT : D ≤ T) (dis : Disjoint A C) (gap : Λ.Gap A C r) :
    Nonempty (Strip Λ A C (r-1) (width D T (inner Λ A).card)) ∨
      min A.card C.card ≤ (inner Λ A).card^2 ∧ T*(inner Λ A).card^2 < r := by
  let a := (inner Λ A).card
  have ha : 1 ≤ a := inner_pos dis gap
  have hr := gap_pos dis gap
  rcases le_or_gt r (T*a^2) with h|h
  · left
    obtain ⟨P⟩ := distance_strip gap hr ((2*r+1)^D) (by
      intro i hi hir z _
      exact ((card_le_card (sphere_ball Λ z i)).trans (Λ.ball_card _ _)).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact ⟨P.widen (short_width ha h)⟩
  have hh : D*a < r := lt_of_le_of_lt
    (Nat.mul_le_mul hT (show a ≤ a^2 by nlinarith)) h
  obtain ⟨i,hi⟩ := long_axis gap hh
  rcases le_or_gt (transverse Λ i).card a with ht|ht
  · left
    obtain ⟨P⟩ := distance_strip gap hr (a*2) (fun j _ _ z _ =>
      (sphere_width i z j).trans (Nat.mul_le_mul_right _ ht))
    exact ⟨P.widen (thin_width ha (dim_pos dis gap))⟩
  · exact Or.inr ⟨large_cross i hi ht dis,h⟩

theorem geometry (hT : D ≤ T) (dis : Disjoint A C) (gap : Λ.Gap A C r) :
    Nonempty (Strip Λ A C (r-1) (width D T (area Λ A C))) ∨
      min A.card C.card ≤ (area Λ A C)^2 ∧ T*(area Λ A C)^2 < r := by
  unfold area
  rcases le_total (inner Λ A).card (inner Λ C).card with he|he
  · rw [min_eq_left he]
    exact strip_from hT dis gap
  rw [min_eq_right he,min_comm A.card C.card]
  exact (strip_from hT dis.symm (gap_flip gap)).imp_left
    (Nonempty.map Strip.reverse)

end ThermalSeparability
