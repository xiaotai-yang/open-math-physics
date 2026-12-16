import Gibbs.Contraction.Trace

/-!
# Repeated contraction with a fixed input radius

At each step the diameter budget decreases by 8r and the buffer
decreases by 4r. A single scale controls all enlarged test regions.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {δ ε : ℝ} {a L k u : ℕ}

def Step (H : Sample d) (r L : ℕ) (δ ε : ℝ) : Prop :=
  ∀ {I : Region d} (i : I ⊆ H.sites), I.Nonempty → Small I L →
  Small (hood H.sites I (4*r)) L →
  ∀ B C : Exterior H.sites (hood H.sites I (4*r)), ∀ w : ℝ, 0 ≤ w →
  CloseOn H B C (hood_sub : hood H.sites I (4*r) ⊆ H.sites) w →
  CloseOn H B C i (δ*w + ε)

lemma scale_sum (k r : ℕ) : 4*r + 4*k*r = 4*(k+1)*r := by ring
lemma grow_sum (k r : ℕ) : 8*(k+1)*r = 8*r + 8*k*r := by ring

lemma iter_error (h : δ ≤ 1) (e : 0 ≤ ε) (k : ℕ) :
    δ*(δ^k + k*ε) + ε ≤ δ^(k+1) + ((k+1:ℕ):ℝ)*ε := by
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  linarith [mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) e) h]

lemma shrunk {I S U : Region d} {i : I ⊆ H.sites}
    {B C : Exterior H.sites S} (q : U ⊆ S) (u : S ⊆ H.sites) :
    CloseOn H (B.shrink q u) (C.shrink q u) i δ ↔ CloseOn H B C i δ := by
  unfold CloseOn Difference
  simp only [Exterior.shrink_value]

lemma Step.iterate (f : Step H r L δ ε) (g : 0 ≤ δ) (h : δ ≤ 1) (e : 0 ≤ ε)
    (i : I ⊆ H.sites) (x : I.Nonempty) (y : Small I u) (z : u+8*k*r ≤ L) :
    Diameter H i (hood H.sites I (4*k*r)) (δ^k+k*ε) := by
  induction k generalizing I u with
  | zero => simpa using Diameter.trivial H i (hood H.sites I 0)
  | succ k ih =>
    rw [grow_sum] at z
    have p := small_hood y H.sites (4*r)
    have q := x.mono (sub_hood (r := 4*r) i)
    have t := ih hood_sub q p (by omega)
    intro B C
    have u : hood H.sites (hood H.sites I (4*r)) (4*k*r) ⊆
        hood H.sites I (4*(k+1)*r) := double_hood (scale_sum k r).le
    have v : hood H.sites I (4*r) ⊆ hood H.sites I (4*(k+1)*r) :=
      hood_mono (by rw [← scale_sum]; omega)
    have s := t.use u hood_sub B C
    have a := f i x (fun _ a _ b => (y _ a _ b).mono (by omega))
      (fun _ a _ b => (p _ a _ b).mono (by omega))
      (B.shrink v hood_sub) (C.shrink v hood_sub) (δ^k+k*ε) (by positivity) ((shrunk v hood_sub).mpr s)
    exact ((shrunk v hood_sub).mp a).relax (iter_error h e k)

end Contraction
end Gibbs
