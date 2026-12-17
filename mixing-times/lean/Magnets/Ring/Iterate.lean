import Magnets.Ring.Tail

/-! # Keeping the same absolute error budget through a sequence of annuli -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}
open Filter
variable {m l : ℕ} {θ : ℝ}

def extent (N : ℕ) := 4*N^N

lemma base_large (v : 1000 ≤ K) (w : 0 < L) : 1 ≤ baseCost K L := by
  unfold baseCost;linarith

lemma capacity_mono (v : 1000 ≤ K) (w : 0 < L) (q : n ≤ r) :
    capacity K L n ≤ capacity K L r :=
  mul_le_mul_of_nonneg_left (by gcongr) (zero_le_one.trans (base_large v w))

lemma max_capacity (v : 1000 ≤ K) (w : 0 < L) (g : 0 < n) :
    1 ≤ capacity K L n :=
  one_le_mul_of_one_le_of_one_le (base_large v w) (one_le_pow₀ (Nat.one_le_cast.mpr g))

lemma Layers.iterate (G : Layers p L α K) (g : 0 < N) (i : R ≤ r) (q : N ≤ r)
    (t : 0 < θ) (v : θ ≤ 1) (w : gainFactor K / N ≤ θ)
    (x : Λ) (a : Axis) (l : ℕ) (j : l ≤ m) :
    Influence D.gibbs x a (extent N*(r*6^l)) (θ^l)
      (accumulate (capacity K L (extent N*(r*6^m))) (exp (-α*r)) l) := by
  have h := g.trans_le q
  let M := capacity K L (extent N*(r*6^m))
  have s : 1 ≤ M := max_capacity G.large G.pos (by unfold extent; positivity)
  induction l with
  | zero =>
    rw [pow_zero,pow_zero,mul_one]
    exact (influence_initial D.gibbs x a _).enlarge le_rfl le_rfl
      (by change 0 ≤ accumulate M _ _; unfold accumulate; positivity)
  | succ l ih =>
    let r' := r*6^l
    let d := extent N*r'
    have y : r ≤ r' := Nat.le_mul_of_pos_right r (by positivity)
    have k : d = outer (4*r') N := by unfold d outer side extent;ring
    have z : 4*r' ≤ d := k.symm ▸ side_min (r:=4*r') g N
    have f : 0 < d := by omega
    have a₀ : d ≤ extent N*(r*6^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by decide : 0 < 6) (by omega)))
    have b := prepare G (i.trans y) z f x.val
    have s' := max_capacity G.large G.pos f
    have b' := b.improve (a:=a) g (by omega) k (ih (by omega))
      ⟨(pow_pos t _).le,pow_le_one₀ t.le v⟩
      (by change 0 ≤ accumulate M _ _; unfold accumulate; positivity) w v
    rw [show extent N*(r*6^l.succ) = 6*d by unfold d r';rw [pow_succ];ring,pow_succ']
    apply b'.enlarge le_rfl le_rfl
    exact accumulate_step s (zero_le_one.trans s') (capacity_mono G.large G.pos a₀)
      (exp_nonneg _) (exp_nonneg _) (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Nat.cast_le.mpr y) (neg_nonpos.mpr G.rate.le))) l

end Magnets.Ward
