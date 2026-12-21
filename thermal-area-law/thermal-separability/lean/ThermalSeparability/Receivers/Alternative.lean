import ThermalSeparability.Receivers.Peel

/-!
For a given memory, either all outputs can be predicted together or one
can move part of the list to the memory and charge all the lost score
to the increase in information. We need no maximizing permutation.
-/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Predict
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {R W A B C : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq R] [DecidableEq W] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] {d n m : ℕ}
  {ρ : State ((R × B) × W)} {f : Panel R W}

/-- A test on the new list which gives the simultaneous score estimate. -/
def Good (d n : ℕ) (ρ : State ((R × B) × W)) (q : ℝ) : Prop :=
  ∃ g : Panel R W, Family R d n g ∧ Signal (q/4) (fun t => g (output ρ t))

/-- A nonempty part of the list can instead be moved to memory. -/
def Move (d n : ℕ) (ρ : State ((R × B) × W)) (q : ℝ) : Prop :=
  ∃ (P U : Type) (_fp : Fintype P) (_fu : Fintype U) (_dp : DecidableEq P) (_du : DecidableEq U)
    (e : P × U ≃ W) (k : ℕ) (g : Panel R U),
    k < n ∧ Family R d k g ∧
    q ≤ g (read R (rev e) (rimState ρ).mat) + 16*conditional (part ρ e)

theorem move_join (e : A × C ≃ W) {f : Panel R A} {g : Panel R C}
    (h : Move d n (part ρ e) (f (rimState (part ρ e)).mat)) (hg : Family R d m g) :
    Move d (n+m) ρ (plus e f g (rimState ρ).mat) := by
  obtain ⟨P,U,fp,fu,dp,du,a,k,u,hk,hu,h⟩ := h
  refine ⟨P,U × C,fp,inferInstance,dp,inferInstance,expand e a,k+m,_,by omega,
    Family.join (Equiv.refl (U × C)) hu hg,?_⟩
  have he : conditional (part ρ (expand e a)) = conditional (part (part ρ e) a) := by
    apply conditional_congr
    rw [part_mat,part_mat,part_mat,read_expand]
  rw [he]
  simp only [plus,LinearMap.add_apply,LinearMap.comp_apply, remain_first, remain_second]
  rw [rim_part] at h
  linarith

theorem good_join (hp : ρ.Faithful) (e : A × C ≃ W) {f : Panel R A} {g : Panel R C}
    (hf : Good d n (part ρ e) (f (rimState (part ρ e)).mat))
    (hg : Good d m (part ρ (rev e)) (g (rimState (part ρ (rev e))).mat)) :
    Good d (n+m) ρ (plus e f g (rimState ρ).mat) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨_,Family.join e hF hG,?_⟩
  have hh := hf.add hg
  simp only [output_part _ hp,rim_part,← add_div] at hh
  exact hh

theorem alternative (hf : Family R d n f) (hp : ρ.Faithful) :
    Good d n ρ (f (rimState ρ).mat) ∨ Move d n ρ (f (rimState ρ).mat) := by
  induction hf generalizing B with
  | idle =>
    left
    exact ⟨_,Family.idle,by simpa only [LinearMap.zero_apply,zero_div] using Signal.zero⟩
  | @leaf Y _ _ M q h hd hm hh hq =>
    let x := ((rimState ρ).mean M).re
    let p := advantage x h
    have hp' : 0 ≤ p := le_max_left _ _
    by_cases hc : 16*conditional ρ ≤ squareGain x h
    · left
      refine ⟨_,Family.leaf (ptRight M) p h hd (pt_preserves hm) hh.pt hp',?_⟩
      have step := forecast_weighted (conditional_profile hp) (prediction hp hm) p h hp'
      refine step.mono ?_ ?_
      · rw [tested_zero hp]
        have he : p*(x-h) = squareGain x h := gain_exact _ _
        have hx : mark M q h (rimState ρ).mat ≤ squareGain x h := mark_le _ hq _ _
        change _ ≤ -4*conditional ρ+2*p*(x-h)-3*p^2/2
        change 16*conditional ρ ≤ p^2 at hc
        change _ ≤ p^2 at hx
        change _ = p^2 at he
        linarith
      · intro t
        have ht : (output ρ t).trace = 1 := by
          obtain ⟨ω,hw,_,_⟩ := channel_output (left ρ) (localChoi_psd _ _ _)
            (localChoi_trace (same_middle ρ) (faithful_right (faithful_left hp)) (edge_re t))
          exact (congrArg trace hw.symm).trans ω.trace_mat
        rw [predicted_eq,trace_mul_comm]
        simp [mark,ht]
    · right
      refine ⟨Y,Unit,inferInstance,inferInstance,inferInstance,inferInstance,putUnit Y,
        0,_,by decide,Family.idle,?_⟩
      rw [LinearMap.zero_apply,zero_add,cost_unit]
      exact (mark_le _ hq _ _).trans (le_of_not_ge hc)
  | @join A C W _ _ _ _ _ _ e n m f g hf hg ih jh =>
    rcases ih (part_faithful hp e) with h|h
    · rcases jh (part_faithful hp (rev e)) with k|k
      · exact Or.inl (good_join hp e h k)
      · right
        have a := move_join (rev e) k hf
        rw [Nat.add_comm m n] at a
        have eq : plus (rev e) g f = plus e f g := by
          unfold plus
          rw [add_comm]
          rfl
        rwa [eq] at a
    · exact Or.inr (move_join e h hg)

end ThermalSeparability.Receivers
