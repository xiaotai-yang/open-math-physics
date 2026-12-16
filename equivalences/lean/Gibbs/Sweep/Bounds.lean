import Gibbs.Sweep.Windows

/-! # Uniform control of the terminal area and information -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Screen

def Blocks (R w a : ℕ) (J θ : ℝ) :=
  ∀ {H : Sample 2} {I : Region 2} {r : ℕ}
    (E : Exterior H.sites (hood H.sites I (buffer R*r))),
    w ≤ r → I.Nonempty → Small I (a*r) →
    RangeOn H.sites H.D R → Incident H.sites H.D J →
    combined H.target (changed H E) (centers I R r) w (level H.sites I R r r) ≤ θ*r^2

lemma blocks (R a : ℕ) (u : 0 ≤ J) (k : 0 < θ) :
    ∃ w, R ≤ w ∧ 0 < w ∧ Blocks R w a J θ := by
  obtain ⟨w,j,p,t⟩ := Potential.width R u (area_pos a R) k
  refine ⟨w,j,p,?_⟩
  intro H I r E v n s x m
  exact t E hood_sub x m hood_sub (fun _ e => center_inside v e)
    (area_bound (p.trans_le v) n s)

lemma terminal (R : ℕ) (n : I.Nonempty) (s : Small I (a*r)) (p : 0 < r) (Λ : Region 2) :
    ((level Λ I R r r).card:ℝ) ≤ area a R*r^2 := by
  have y : level Λ I R r r ⊆ centers I R r :=
    fun x h => includes (Nat.zero_le r) h (mem_ball.mpr (near_self x _))
  exact (Nat.cast_le.mpr (card_le_card y)).trans (area_bound p n s)

end Gibbs.Sweep
