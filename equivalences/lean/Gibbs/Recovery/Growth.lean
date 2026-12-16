import Gibbs.Recovery.Variation

/-!
# A bound for long times by the cost of a single cut

Delete all terms coupling the seed to its complement. The seed stays
on its original subsystem. Absorb the deleted terms with an exponential
in the remaining time, without a regularity requirement at the two ends.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {D C : Moves X} {A : Set X} {V : Set (Probe X)}
  {t u g M : ℝ} {x : X} {φ : Probe X}

structure CutCost (D C : Moves X) (A : Set X) (V : Set (Probe X)) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  pulses : D.pulse ⊆ C.pulse
  localize : ∀ ⦃t x⦄, Path C A t x → x ∈ A
  local_bound : ∀ φ ∈ V, ∀ x ∈ A, ‖φ x‖ ≤ 1
  price : ∀ M ∈ D.step, ∃ L ∈ C.step, ∀ ⦃u φ⦄, Back D V u φ →
    ∀ H : ℝ, 0 ≤ H → (∀ ⦃ψ⦄, Back D V u ψ → ∀ x ∈ A, ‖ψ x‖ ≤ H) → ∀ x ∈ A, ‖φ (L x - M x)‖ ≤ g * H

def Growth (D : Moves X) (A : Set X) (V : Set (Probe X)) (v M : ℝ) :=
  0 ≤ M ∧ ∀ ⦃u φ⦄, Back D V u φ → ∀ x ∈ A, ‖φ x‖ ≤ M * exp (v*u)

lemma Controlled.growth (d : Controlled D A V) {v : ℝ} (hv : 0 ≤ v) :
    ∃ M, Growth D A V v M := by
  obtain ⟨H,h,k⟩ := d.read
  refine ⟨H,h,fun u φ b x hx => ?_⟩
  obtain ⟨ψ,w,y,p,e⟩ := b.join (.start hx)
  rw [e]
  exact (k _ w _ (d.norm p)).trans (le_mul_of_one_le_right h
    (one_le_exp (mul_nonneg hv b.time)))

lemma reverse_barrier (a v T r : ℝ) :
    HasDerivAt (fun t => -a * exp (v*(T-t))) (v*a*exp (v*(T-r))) r := by
  have h := ((((hasDerivAt_id' r).const_sub T).const_mul v).exp.const_mul (-a))
  convert h using 1
  ring

lemma Path.pull (p : Path D A t x) (b : Back D V u φ) :
    ∃ y ∈ A, ∃ ψ, Back D V (t+u) ψ ∧ φ x = ψ y := by
  induction p generalizing u φ with
  | start a => exact ⟨_,a,φ,by rwa [zero_add],rfl⟩
  | pulse _ l ih => exact ih (b.pulse l)
  | step _ l h ih =>
    rw [add_assoc, add_comm _ u]
    exact ih (b.step l h)

variable [CompleteSpace X]

lemma CutCost.improve (k : CutCost D C A V g) (h : Growth D A V (2*g) M) :
    Growth D A V (2*g) (2*(1/2)+M/2) := by
  have hn := h.1
  refine ⟨by positivity,fun T φ b x hx => ?_⟩
  obtain ⟨ψ,w,y,p,e⟩ := b.join (.start hx)
  rw [zero_add] at p
  have c : ∀ L ∈ D.step, ∃ K ∈ C.step, ∀ ⦃t u r θ⦄, Path C A t u →
      Back D V r θ → t+r = T →
      ‖θ (K u - L u)‖ ≤ 2*g*(M/2)*exp (2*g*(T-t)) := by
    intro L l
    obtain ⟨K,j,q⟩ := k.price _ l
    refine ⟨K,j,fun t u r θ path back eq => ?_⟩
    have v := q back (M*exp (2*g*r)) (by positivity) (fun _ a => h.2 a) _ (k.localize path)
    rw [show T-t = r by linarith]
    exact v.trans (le_of_eq (by ring))
  obtain ⟨z,pz,wz⟩ := compare p (reverse_barrier (M/2) (2*g) T) k.pulses c
  have q := wz (.read w) (add_zero _)
  simp only [map_sub,sub_self, mul_zero,exp_zero,sub_zero] at q
  rw [e]
  have g₀ := k.nonneg
  have hE : 1 ≤ exp (2*g*T) := one_le_exp (by have := b.time; positivity)
  have h₁ := k.local_bound _ w _ (k.localize pz)
  have m := norm_sub_le (ψ z) (ψ z - ψ y)
  rw [sub_sub_cancel] at m
  linarith

theorem CutCost.long (k : CutCost D C A V g) (d : Controlled D A V)
    (p : Path D A t x) (v : φ ∈ V) : ‖φ x‖ ≤ 2 * exp (2*g*t) := by
  have hn := k.nonneg
  rw [← div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (show (4:ℝ)*(1/2) ≤ 2 by norm_num)
  apply improve_by_half (d.growth (by positivity : 0 ≤ 2*g)) (fun _ a => a.1) (fun _ => k.improve)
  intro M h
  rw [div_le_iff₀ (exp_pos _)]
  obtain ⟨y,a,ψ,b,e⟩ := p.pull (.read v)
  rw [add_zero] at b
  rw [e]
  exact h.2 b _ a

end Gibbs.Recovery
