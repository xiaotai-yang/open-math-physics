import Magnets.Flow.Ratio

/-! # Partition estimates on two separated sets of pulses -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)

lemma apart_sub (d : Apart n S T) (l : U ⊆ S) (m : V ⊆ T) : Apart n U V :=
  fun x u y v => d x (l u) y (m v)

lemma Free.after (l : Free L S) (d : Disjoint S T) : Free (unused L T) S :=
  fun i m => mem_unused.mpr ⟨l i m,disjoint_left.mp d m⟩

namespace Guard

lemma log_pair (g : Guard s a C L A B) (h : Tiny δ C)
    (v : Word s δ S G) (w : Word s δ T H) (l : Free L S) (m : Free L T)
    (d : Apart n S T) :
    log (value (A*G*H)) - log (value (A*G)) -
      (log (value (A*H)) - log (value A)) ≤ T.card * exp (-a*n) := by
  induction w generalizing L A B with
  | nil => simp
  | @atom i P t p e =>
    have r := mem_singleton_self i.val
    rw [card_singleton,Nat.cast_one,one_mul]
    exact g.log_remote h v l (mem_unused.mpr
      ⟨m i r,disjoint_singleton_right.mp (Rotation.away_disjoint d)⟩) p e (d.symm i.val r)
  | @pair T U H M w f k ih jh =>
    have y := apart_sub d (Subset.refl S) (subset_union_left (s₁:=T))
    have z := apart_sub d (Subset.refl S) (subset_union_right (s₂:=U))
    have o := ih g l m.part y
    obtain ⟨_,b⟩ := g.play h w m.part
    have r := jh b (l.after (Rotation.away_disjoint y)) (m.rest k) z
    have c := supported_commute v.support w.support (Rotation.away_disjoint y)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc A H,c.right_comm A,
      card_union_of_disjoint k,Nat.cast_add,add_mul]
    rw [c.right_comm A] at o
    linarith only [o,r]

theorem pair (g : Guard s a C L A B) (h : Tiny δ C)
    (v : Word s δ S G) (w : Word s δ T H) (l : Free L S) (m : Free L T)
    (d : Apart n S T) :
    value (A*G*H)*value A ≤ value (A*G)*value (A*H)*exp (T.card*exp (-a*n)) := by
  obtain ⟨_,f⟩ := g.play h v l
  obtain ⟨_,j⟩ := g.play h w m
  obtain ⟨_,k⟩ := f.play h w (m.after (Rotation.away_disjoint d).symm)
  rw [← log_le_log_iff (mul_pos k.mass g.mass)
    (mul_pos (mul_pos f.mass j.mass) (exp_pos _)),log_mul k.mass.ne' g.mass.ne',
    log_mul (mul_pos f.mass j.mass).ne' (exp_pos _).ne',
    log_mul f.mass.ne' j.mass.ne',log_exp]
  linarith only [g.log_pair h v w l m d]

end Guard
end Magnets.Lee.Flow
