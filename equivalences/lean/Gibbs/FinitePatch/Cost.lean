import Gibbs.FinitePatch.Sum

/-! # Accumulating the row errors over a bounded patch -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}


def drift (s p : ℕ) : ℝ := ((7*s+3:ℕ):ℝ)^p
def loss (d s p : ℕ) : ℝ := (countAt d s:ℝ) * (3*drift s p)

lemma drift_pos (s p : ℕ) : 0 < drift s p := by unfold drift;positivity

lemma loss_pos (d s p : ℕ) : 0 < loss d s p := by
  have q := drift_pos s p
  unfold loss countAt
  positivity

lemma close {y : H.sites} (g : y ∈ window H x s) : Near (7*s) x y.val :=
  (in_each.mp (box_sub _ _ _ (mem_filter.mp g).2)).2

lemma card (H : Sample d) (x : Site d) (s : ℕ) :
    (window H x s).card ≤ countAt d s :=
  (terms_card _ _).trans (box_card _ _ _)

lemma bound (f : Fine F p C δ B) (i : H ∈ F) (x : Site d) (s : ℕ) (h : 0 ≤ δ) :
    Tiny (Layout.data d) x p (δ*loss d s p) (collected (rest B) H x s) := by
  have u (y : H.sites) (l : y ∈ window H x s) (a : Axis) :
      Tiny (Layout.data d) x p (δ*drift s p) (atSeed (rest B) H y a) :=
    Moment.move (f.clean i y a) (close l)
  have k := Moment.const_sum (X:=window H x s) fun y l =>
    Moment.const_sum (X:=univ) fun a _ => u y l a
  apply Moment.mono k
  rw [card_univ,show Fintype.card Axis = 3 by rfl,Nat.cast_ofNat]
  have v := (drift_pos s p).le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card H x s))
    (by positivity : 0 ≤ 3*(δ*drift s p))).trans_eq (by unfold loss;ring)

end Gibbs.FinitePatch
