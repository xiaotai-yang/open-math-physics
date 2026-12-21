import JointAreaLaws.Distill.Singlet

/-! A nonnegative local expression after adding a uniform allowance.
It lets us keep only legal codewords even if the original state has
coherence between legal and illegal sectors. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {Z I : Type} [Fintype Z] [Fintype I] [DecidableEq I]

def payoff (S : Z → Finset I) (T : I → Z → Z) (v : Z → ℂ) (z : Z) :=
  (S z).card * ‖v z‖^2 - 524288 * ∑ i ∈ S z, ‖v z + v (T i z)‖^2

def funded (S : Z → Finset I) (T : I → Z → Z) (v : Z → ℂ) (z : Z) :=
  payoff S T v z + 1048576 * ∑ i,(‖v z‖^2 + ‖v (T i z)‖^2)

omit [Fintype Z] [DecidableEq I] in
theorem funded_nn (S : Z → Finset I) (T : I → Z → Z) (v : Z → ℂ) (z : Z) :
    0 ≤ funded S T v z := by
  have h : ∑ i ∈ S z,‖v z + v (T i z)‖^2 ≤ 2 * ∑ i,(‖v z‖^2 + ‖v (T i z)‖^2) := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro i _
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v z) (v (T i z))) 2
      nlinarith [sq_nonneg (‖v z‖ - ‖v (T i z)‖)]
    · intro i _ _;positivity
  unfold funded payoff
  linarith [show 0 ≤ (↑(S z).card:ℝ)* ‖v z‖^2 by positivity]

omit [DecidableEq I] in
theorem funded_total (S : Z → Finset I) (T : I → Z → Z)
    (hT : ∀ i,Function.Involutive (T i)) (v : Z → ℂ) :
    ∑ z,funded S T v z =
    ∑ z,payoff S T v z + 2097152*Fintype.card I * mass v := by
  unfold funded
  rw [sum_add_distrib,← mul_sum,sum_comm (s := (univ : Finset Z)) (t := (univ : Finset I))]
  have h (i) : (∑ z, (‖v z‖^2 + ‖v (T i z)‖^2)) = 2*mass v := by
    rw [sum_add_distrib,two_mul]
    exact congrArg (_ + ·) (Equiv.sum_comp ((hT i).toPerm _) (fun z => ‖v z‖^2))
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  ring

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
namespace Decoder
variable (W : Decoder A B U V I)
abbrev Record (U V I : Type) := (U × V) × Label I

def step (i : I) (z : Record U V I) : Record U V I :=
  if i ∈ W.keep z.1 then (z.1,swapBit i z.2) else z

omit [Fintype A] [Fintype B] [Fintype I] [Fintype U] [Fintype V] in
theorem invol (i : I) : Function.Involutive (W.step i) := by
  intro z
  by_cases h : i ∈ W.keep z.1 <;> simp [step,h]

def record := coord W.fst W.snd

omit [Fintype A] [Fintype B] in
theorem gain_sum (v : Vec A B) : W.gain v =
    ∑ z,payoff (fun z => W.keep z.1) W.step (plant W.record v) z := by
  rw [gain,Fintype.sum_prod_type (f := payoff _ _ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [gain_branch]
  simp only [payoff,mass,sum_sub_distrib,← mul_sum]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i hi => ?_
  simp only [symmetric,Pi.add_apply,Function.comp_apply,step,hi,if_true]
  rfl

def selected {G : Type} (a : G → A × B) (p : G) := W.keep (W.record (a p)).1

theorem code_bound {G : Type} [Fintype G] (a : G ↪ A × B)
    (T : I → G → G) (he : ∀ i p,W.record (a (T i p)) = W.step i (W.record (a p))) (v : Vec A B) :
    (∑ p,payoff (W.selected a) T (v ∘ a) p) ≤
      W.gain v + 2097152*Fintype.card I*(mass v - mass (v ∘ a)) := by
  let S (z : Record U V I) := W.keep z.1
  have ht (i) : Function.Involutive (T i) := by
    intro p
    apply a.injective
    apply W.record.injective
    rw [he,he,W.invol]
  have h : ∑ p,funded (W.selected a) T (v ∘ a) p ≤
      ∑ z,funded S W.step (plant W.record v) z := by
    apply Tape.sum_embed (fun p => W.record (a p)) (funded_nn _ _ _)
      (fun _ _ => mem_univ _) (W.record.injective.comp a.injective).injOn
    intro p _
    simp only [funded,payoff,S,← he,plant_in,Function.comp_apply,selected,le_refl]
  rw [funded_total _ _ ht,funded_total _ _ W.invol,plant_mass] at h
  rw [gain_sum]
  unfold S at h
  linarith

end Decoder
end JointAreaLaws.Distill
