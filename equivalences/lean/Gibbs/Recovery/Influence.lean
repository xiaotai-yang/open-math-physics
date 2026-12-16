import Gibbs.Recovery.Growth

/-!
# Propagation with an arbitrary remaining evolution

A single weighted bound suffices in place of a time-ordered series.
The exceptional indices touch the source, where no smoothness or
interaction norm of the internal Hamiltonian is assumed.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {D C : Moves X} {A : Set X} {V : Set (Probe X)}
  {t u T : ℝ} {x y : X} {φ : Probe X}
  {ι : Type*} [Fintype ι] {P : ι → Endo X} {w : ι → ℝ} {v M R : ℝ}

def Seen (D : Moves X) (V : Set (Probe X)) (P : ι → Endo X) (w : ι → ℝ)
    (x : X) (u R : ℝ) :=
  ∀ ⦃φ⦄, Back D V u φ → ∀ j, ‖φ ((P j - 1) x)‖ ≤ R * w j

def RegularIndex (D C : Moves X) (A : Set X) (V : Set (Probe X))
    (P : ι → Endo X) (w : ι → ℝ) (v : ℝ) (i : ι) : Prop :=
  (∀ x ∈ A, (P i - 1) x = 0) ∧
  (∀ U ∈ C.pulse, ∀ x, (P i - 1) (U x) = U ((P i - 1) x)) ∧
  ∀ L ∈ C.step, ∃ N ∈ D.step, ∀ ⦃t x u φ⦄, Path C A t x → Back D V u φ →
    ∀ R : ℝ, 0 ≤ R → Seen D V P w x u R →
      ‖φ (defect L N (P i - 1) x)‖ ≤ (v/2) * R * w i

structure Spreads (D C : Moves X) (A : Set X) (V : Set (Probe X))
    (P : ι → Endo X) (w : ι → ℝ) (v : ℝ) : Prop where
  below : C.below D
  pulse : ∀ i, P i ∈ D.pulse
  pos : ∀ i, 0 < w i
  nonneg : 0 ≤ v
  step : ∀ i, 1 ≤ w i ∨ RegularIndex D C A V P w v i

def Profile (D C : Moves X) (A : Set X) (V : Set (Probe X)) (P : ι → Endo X)
    (w : ι → ℝ) (v T R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ⦃t x u⦄, Path C A t x → t+u ≤ T →
    Seen D V P w x u (R * exp (v*t))

namespace Spreads

variable (a : Spreads D C A V P w v) (m : Ceiling D A V T M)
include a m

omit [Fintype ι] in
lemma rough (p : Path C A t x) (b : Back D V u φ) (h : t+u ≤ T) (i : ι) :
    ‖φ ((P i - 1) x)‖ ≤ 2*M := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub]
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (m.join ((p.mono a.below).pulse (a.pulse i)) b h)
    (m.join (p.mono a.below) b h)

lemma exists_profile : ∃ R, Profile D C A V P w v T R := by
  have hn := m.1
  let f (i) := 2*M / w i
  have hp (i) (_hi : i ∈ Finset.univ) : 0 ≤ f i :=
    div_nonneg (by positivity) (a.pos i).le
  have ht := Finset.sum_nonneg hp
  refine ⟨_,ht,fun t x u p h φ b i => ?_⟩
  apply (a.rough m p b h i).trans
  have d := (div_le_iff₀ (a.pos i)).mp (show f i ≤ ∑ j, f j from
    Finset.single_le_sum hp (Finset.mem_univ i))
  exact d.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht
    (one_le_exp (mul_nonneg a.nonneg p.time))) (a.pos i).le)

variable [CompleteSpace X]

omit [Fintype ι] in
lemma improve (r : Profile D C A V P w v T R) :
    Profile D C A V P w v T (2*M+R/2) := by
  have hm := m.1
  have hr := r.1
  refine ⟨by positivity,fun t x u p h φ b i => ?_⟩
  have e : 1 ≤ exp (v*t) := one_le_exp (mul_nonneg a.nonneg p.time)
  have hw := a.pos i
  rcases a.step i with z | ⟨z,k,q⟩
  · apply (a.rough m p b h i).trans
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ R/2)).trans
      ((le_mul_of_one_le_right (by positivity) e).trans
        (le_mul_of_one_le_right (by positivity) z))
  · have g : ∀ L ∈ C.step, ∃ N ∈ D.step, ∀ ⦃r' y s ψ⦄, Path C A r' y →
        Back D V s ψ → r'+s=t+u → ‖ψ (defect L N (P i - 1) y)‖ ≤
          (R*w i/2)*(exp (v*r')*v) := by
      intro L l
      obtain ⟨N,n,j⟩ := q L l
      refine ⟨N,n,fun t' y s ψ p' b' eq => ?_⟩
      exact (j p' b' _ (by positivity : 0 ≤ R*exp (v*t'))
        (r.2 p' (eq.trans_le h))).trans (le_of_eq (by ring))
    have n := track p (exp_barrier (R*w i/2) v) z a.below.2 k g b rfl
    simp only [mul_zero,exp_zero] at n
    apply n.trans
    linarith [mul_nonneg hr hw.le, mul_nonneg hm (mul_nonneg (exp_pos (v*t)).le hw.le)]

theorem influence (p : Path C A t x) (h : t+u ≤ T) :
    Seen D V P w x u (4*M*exp (v*t)) := by
  intro φ b i
  rw [mul_assoc, ← div_le_iff₀ (mul_pos (exp_pos _) (a.pos i))]
  apply improve_by_half (a.exists_profile m) (fun _ k => k.1) (fun _ => a.improve m)
  intro R k
  rw [div_le_iff₀ (mul_pos (exp_pos _) (a.pos i)), ← mul_assoc]
  exact k.2 p h b i

end Spreads
end Gibbs.Recovery
