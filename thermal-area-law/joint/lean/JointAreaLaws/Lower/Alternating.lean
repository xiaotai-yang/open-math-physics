import JointAreaLaws.Lower.Pressure
import Mathlib.GroupTheory.Perm.Sign

/-! A zero-energy alternating tensor. All its amplitudes are supported
on bijective data strings and legal clock configurations. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Matrix Equiv Gibbs Real Finset

variable {m n : ℕ} (u : Fin (n+1) ≃ Bits m)

open Classical in
def alternating (d : Data m n) : ℂ :=
  if h : Function.Bijective d then
    ((Perm.sign ((Equiv.ofBijective d h).trans u.symm) : ℤ) : ℂ)
  else 0

theorem alternating_self : alternating u u = 1 := by
  rw [alternating,dif_pos u.bijective]
  have h : (Equiv.ofBijective (⇑u) u.bijective).trans u.symm = (1 : Perm (Fin (n+1))) := by
    ext; simp
  rw [h];simp

theorem alternating_swap (e : Fin n) (d : Data m n) :
    alternating u (Cmd.gate e true d) = -alternating u d := by
  let p := Equiv.swap e.castSucc e.succ
  change alternating u (d ∘ p) = _
  have ht := Function.Bijective.of_comp_iff d p.bijective
  by_cases hd : Function.Bijective d
  · have h : (Equiv.ofBijective (d ∘ p) (ht.mpr hd)).trans u.symm =
        (Equiv.ofBijective d hd).trans u.symm * p := by ext; rfl
    rw [alternating,dif_pos (ht.mpr hd),h,Perm.sign_mul,
      show Perm.sign p = -1 from Perm.sign_swap (by simp [Fin.ext_iff]),
      alternating,dif_pos hd]
    simp
  rw [alternating,dif_neg (mt ht.mp hd),alternating,dif_neg hd,neg_zero]

theorem alternating_gate (e : Fin n) (b : Bool) (d : Data m n) :
    Rule.phase b * alternating u (Cmd.gate e b d) = alternating u d := by
  cases b
  · simp [Cmd.gate,Rule.phase]
  · rw [alternating_swap];simp [Rule.phase]

variable [NeZero m]
def gnd (p : Good m n) := (√(wt p.1.val) : ℂ) * alternating u p.2
def trial : Space m n → ℂ := plant (code m n) (gnd u)

theorem trial_ne : trial u ≠ 0 := by
  let x : World m n := fun _ => idle
  have h : Legal x := fun _ _ _ => Or.inr reach_idle
  let p : Good m n := (⟨x,(legal_iff _).mpr h⟩,u)
  intro he
  have ht := congrFun he (code m n p)
  rw [trial,plant_in,gnd,show p.2 = ⇑u from rfl,alternating_self,mul_one,Pi.zero_apply] at ht
  exact (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (wt_pos _)).ne') ht

theorem trial_move (e : Fin n) (g : Cmd m) (p : Good m n) :
    (g.rule e).difference (gnd u) p = 0 := by
  let x := p.1.val
  change (Cmd.scale (x e) g:ℂ) * ((√(wt x):ℂ) * alternating u p.2) -
    Rule.phase (Cmd.twist (x e) g) * ((Cmd.scale (g.applyAt x e e) g : ℂ) *
      ((√(wt (g.applyAt x e)):ℂ) * alternating u (Cmd.gate e (Cmd.twist (x e) g) p.2))) = 0
  rw [← mul_assoc,← mul_assoc (Cmd.scale (g.applyAt x e e) g : ℂ),
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  change (Cmd.conduct x e g : ℂ) * alternating u p.2 -
    _ * ((Cmd.conduct (g.applyAt x e) e g : ℂ) * _) = _
  rw [Cmd.conduct_move,mul_left_comm (Rule.phase _),alternating_gate,sub_self]

theorem trial_device (e : Fin n) (g : Cmd m) : form (g.device e).term (trial u) = 0 := by
  have hm := g.device_maps e
  rw [Rule.term_form]
  apply sum_eq_zero
  intro y _
  have he : (g.device e).difference (trial u) y = 0 := by
    by_cases h : y ∈ Set.range (code m n)
    · obtain ⟨p,rfl⟩ := h
      rw [Rule.map_difference _ hm,show trial u ∘ (code m n) = gnd u by
          funext p; exact plant_in _ _ _,trial_move]
    have h' := Rule.jump_out _ hm y h
    rw [Rule.difference,trial,plant_out _ _ _ h,plant_out _ _ _ h'];simp
  rw [he,norm_zero,zero_pow (by decide)]

theorem trial_energy : form (ham m n) (trial u) = 0 := by
  rw [ham_eq,form_add,form_sum]
  simp only [form_sum,trial_device,sum_const_zero,add_zero,check_form]
  refine sum_eq_zero fun z _ => sum_eq_zero fun y _ => ?_
  by_cases h : y ∈ Set.range (code m n)
  · obtain ⟨p,rfl⟩ := h
    rw [bad_good,zero_mul]
  rw [trial,plant_out _ _ _ h];simp

theorem ground_bound (hn : n+1 = 2^m) (E : Energy (Space m n)) {β : ℝ}
    (he : E.mat = (β:ℂ) • ham m n) : 1 ≤ E.Z := by
  let u : Fin (n+1) ≃ Bits m := Fintype.equivOfCardEq (by simp [Bits,hn])
  exact Z_ground _ (trial u) (trial_ne u) (by rw [he,form_scale,trial_energy,mul_zero])

end JointAreaLaws.Lower.Tape
