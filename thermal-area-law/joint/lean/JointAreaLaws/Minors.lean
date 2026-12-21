import JointAreaLaws.Sections

/-!
A summable determinant criterion. We allow eight slabs per interpolation
unit and hence have more decay than needed. Cross interpolation at every
integer rank costs a factor n in the error. No infinite series of operators
or a choice of a maximizing determinant is required.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Finset
open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {p q B : ℝ} {X : Op (ι × κ)}

def MinorDecay (q : ℝ) (X : Op (ι × κ)) (B : ℝ) : Prop :=
  ∀ P : Pivot (sample q X), 0 < P.size → P.mass ≤ (B / (P.size:ℝ)^3)^P.size

theorem MinorDecay.approximate (h : MinorDecay q X B) (hb : 0 < B) (n : ℕ) :
    ∃ Y : Op (ι × κ), Short Y n ∧
      ∀ L R, ‖sample q X L R - sample q Y L R‖ ≤ B / ((n:ℝ)+1)^3 := by
  obtain ⟨P,hn,hP⟩ := Pivot.approximate (sample q X) n
    (show 0 < B / ((n:ℝ)+1)^3 by positivity) (by
      intro Q hq
      have k := h Q (by omega)
      rwa [hq,Nat.cast_add,Nat.cast_one] at k)
  refine ⟨P.tensor,⟨_,P.fin,P.lFactor,P.rFactor,hn,rfl⟩,fun L R => ?_⟩
  rw [P.sample_tensor]
  exact hP _ _

private theorem step_cost {x B : ℝ} (hx : 0 ≤ x) (hb : 0 < B) :
    16*B*(1-1/(x+1)) + ((x+1)+x) * (2*(B/(x+1)^3)*2) ≤ 16*B*(1-1/(x+1+1)) := by
  field_simp
  nlinarith [sq_nonneg x]

theorem MinorDecay.accumulate (h : MinorDecay q X B) (hb : 0 < B)
    (hp : 1 < p) (hpq : 1/p + 1/q = 1) (n : ℕ)
    (Y : Op (ι × κ)) (hy : Short Y n)
    (e : ∀ L R, ‖sample q X L R - sample q Y L R‖ ≤ B/((n:ℝ)+1)^3) :
    Cheap p Y (16*B*(1-1/((n:ℝ)+1))) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨α,ia,L,R,hl,rfl⟩ := hy
    haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact ⟨_,⟨α,ia,L,R,rfl,rfl⟩,by simp⟩
  | succ n ih =>
    obtain ⟨Z,hz,ez⟩ := h.approximate hb n
    have c := ih Z hz ez
    have hδ : 0 ≤ 2*(B/((n:ℝ)+1)^3) := by positivity
    have hc := cheap_of_short hp hpq (hy.sub hz) hδ (by
      intro L R
      rw [sample,Matrix.mul_sub,trace_sub]
      change ‖sample q Y L R - sample q Z L R‖ ≤ _
      have he := e L R
      rw [Nat.cast_succ] at he
      have hle : B / ((n:ℝ)+1+1)^3 ≤ B / ((n:ℝ)+1)^3 := by
        gcongr
        linarith
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (sample q X L R) _).trans
        (add_le_add (by rw [norm_sub_rev];exact he.trans hle) (ez L R)))
    have ha := c.add hc
    rw [add_sub_cancel, Nat.cast_add, Nat.cast_succ] at ha
    rw [Nat.cast_succ]
    exact ha.mono (step_cost (Nat.cast_nonneg _) hb)

theorem MinorDecay.cheap (h : MinorDecay q X B) (hb : 0 < B)
    (hp : 1 < p) (hpq : 1/p + 1/q = 1) :
    Cheap p X (16*B) := by
  obtain ⟨L,R,e,_,_⟩ := schmidt_decomposition X
  have hs : Short X (Fintype.card (ι × ι)) := ⟨_,inferInstance,L,R,le_rfl,e⟩
  refine (h.accumulate hb hp hpq _ X hs ?_).mono ?_
  · intro L R; rw [sub_self,norm_zero]; positivity
  · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem MinorDecay.bound (h : MinorDecay q X B) (hb : 0 < B)
    (hp : 1 < p) (hpq : 1/p + 1/q = 1) : projective p X ≤ 16*B :=
  (h.cheap hb hp hpq).bound

end JointAreaLaws
