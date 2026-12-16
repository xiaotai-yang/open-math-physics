import Gibbs.FinitePatch.Choice
import Gibbs.JumpPatch.Uniform

/-! # The difference between the exact patch and the finite row expansion -/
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


def window (H : Sample d) (x : Site d) (s : ℕ) :=
  terms H.sites (boxAt H.sites x s)

def collected (X : Seed) (H : Sample d) (x : Site d) (s : ℕ) : Op (Block H) :=
  ∑ y ∈ window H x s, ∑ a : Axis, atSeed X H y a

def finite (B : Bins r ε) (H : Sample d) (x : Site d) (s : ℕ) : Op (Block H) :=
  ∑ y ∈ window H x s, ∑ a : Axis, ∑ u ∈ B.points,
    (atSeed (first u) H y a)ᴴ * atSeed (last B u) H y a

lemma exact_sum (B : Bins r ε) (H : Sample d) (x : Site d) (s : ℕ) :
    collected (rest B) H x s = JumpPatch.patch H x s - finite B H x s := by
  simp only [collected,window,atSeed,rest,Binning.residual,Binning.gram,
    sum_sub_distrib,JumpPatch.patch,JumpPatch.actual,JumpPatch.site,finite,first,last]

lemma clean (B : Bins r ε) (H : Sample d) (x : Site d) (s : ℕ) :
    collected (rest B) H x s * (reference H).mat = 0 := by
  rw [exact_sum,Matrix.sub_mul,JumpPatch.patch,JumpPatch.vanish,zero_sub,neg_eq_zero]
  have k (y : H.sites) (a : Axis) (u : ℝ) :
      atSeed (last B u) H y a * (reference H).mat = 0 :=
    packet_kills B H.energy (onsite H.sites (y,a)) u
  simp only [finite,Finset.sum_mul,Matrix.mul_assoc,k,mul_zero,sum_const_zero]

end Gibbs.FinitePatch
