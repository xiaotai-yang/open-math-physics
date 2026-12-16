import Gibbs.Recovery.Influence

/-!
# Closing the short-time estimate

Each test is small on the evolution with the far cut removed. Compare
all full words to such words before taking the best common bound. The
large, dimension-dependent initial bound disappears.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {D C : Moves X} {A : Set X} {V : Set (Probe X)}
  {t u T : ℝ} {x y : X} {φ : Probe X}
  {ι : Type*} [Fintype ι] {P : ι → Endo X} {w : ι → ℝ} {v M R : ℝ}
  {g : ℝ}

structure Separates (D C : Moves X) (A : Set X) (V : Set (Probe X))
    (P : ι → Endo X) (w : ι → ℝ) (v g : ℝ) : Prop extends Spreads D C A V P w v where
  price_nonneg : 0 ≤ g
  pulses_back : D.pulse ⊆ C.pulse
  local_bound : ∀ ⦃t x⦄, Path C A t x → ∀ φ ∈ V, ‖φ x‖ ≤ 1
  price : ∀ M ∈ D.step, ∃ L ∈ C.step,
    ∀ ⦃t x u φ⦄, Path C A t x → Back D V u φ → ∀ R : ℝ, 0 ≤ R →
      Seen D V P w x u R → ‖φ (L x - M x)‖ ≤ g * R

namespace Separates

variable [CompleteSpace X]
  (a : Separates D C A V P w v g)
include a

lemma difference (m : Ceiling D A V T M) (p : Path D A t x) (h : t ≤ T) :
    ∃ y, Path C A t y ∧ ∀ φ ∈ V, ‖φ (y-x)‖ ≤ g * (4*M*exp (v*T))*t := by
  have hn := m.1
  let d := g * (4*M*exp (v*T))
  have k : ∀ L ∈ D.step, ∃ K ∈ C.step,
      ∀ ⦃r y s ψ⦄, Path C A r y → Back D V s ψ → r+s=t → ‖ψ (K y-L y)‖ ≤ d := by
    intro L l
    obtain ⟨K,n,r⟩ := a.price _ l
    refine ⟨K,n,fun j z u φ path b eq => ?_⟩
    have le : j+u ≤ T := eq.trans_le h
    apply (r path b _ (by positivity : 0 ≤ 4*M*exp (v*j))
      (a.influence m path le)).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right b.time).trans le) a.nonneg)) (by positivity)) a.price_nonneg
  have db (s : ℝ) : HasDerivAt (fun r => d*r) d s := by
    simpa using (hasDerivAt_id' s).const_mul d
  obtain ⟨y,q,w⟩ := Gibbs.Recovery.compare p db a.pulses_back k
  exact ⟨y,q,fun ψ j => by simpa [d] using w (.read j) (add_zero _)⟩

theorem ceiling (d : Controlled D A V) (small : 8 * g * exp (v*T)*T ≤ 1) :
    Ceiling D A V T 2 := by
  have hn := a.price_nonneg
  have improve (M : ℝ) (m : Ceiling D A V T M) :
      Ceiling D A V T (2*(1/2)+M/2) := by
    have hp := m.1
    refine ⟨by positivity,fun t x p h φ z => ?_⟩
    obtain ⟨y,q,w⟩ := a.difference m p h
    have k := w φ z
    rw [map_sub] at k
    have j := norm_sub_le (φ y) (φ y-φ x)
    rw [sub_sub_cancel] at j
    have e := k.trans (mul_le_mul_of_nonneg_left h (by positivity))
    linarith [a.local_bound q _ z, mul_le_mul_of_nonneg_left small hp]
  refine ⟨by norm_num,fun t x p h φ z => ?_⟩
  exact (improve_by_half (d.ceiling T) (fun _ r => r.1) improve
    (fun _ r => r.2 p h φ z)).trans (by norm_num)

theorem short (d : Controlled D A V) (small : 8 * g * exp (v*T)*T ≤ 1)
    (p : Path D A t x) (h : t ≤ T) :
    (∀ φ ∈ V, ‖φ x‖ ≤ 2) ∧
    ∃ y, Path C A t y ∧ ∀ φ ∈ V, ‖φ (y-x)‖ ≤ 8*g*exp (v*T)*t := by
  have k := a.ceiling d small
  obtain ⟨y,q,r⟩ := a.difference k p h
  exact ⟨k.2 p h, y,q,fun ψ j => (r ψ j).trans (le_of_eq (by ring))⟩

end Separates
end Gibbs.Recovery
