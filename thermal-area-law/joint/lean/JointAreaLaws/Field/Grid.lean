import JointAreaLaws.Field.Tag

/-! The same bounds and the same compression dimension suffice at every rational interpolation node, regardless of the exterior. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Kernel Process
variable {A B Y Z : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {k d j : ℕ} [NeZero d] {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    [∀ i,Nonempty (W i)] {P : Pair Y Z} {b c r D w s : ℝ} {z : ℂ}

def time (s D : ℝ) (j i : ℕ) : ℂ := (s:ℂ)*Sampling.node D (2*j) i

structure Grid (s D r w : ℝ) (z : ℂ) (j : ℕ) : Prop where
  positive : 0 ≤ s
  radius : 0 < D
  target : 0 < z.re
  nonempty : 0 < j
  enough : Sampling.gap D z*(w+Sampling.gap D z) ≤ j
  degree : 2*w ≤ j
  weak : s*(3*D) ≤ r

theorem Grid.small (h : Grid s D r w z j) (i : ℕ) (hi : i ≤ 2*j) :
    ‖time s D j i‖ ≤ r := by
  obtain ⟨ha,hb⟩ := Sampling.node_size h.radius (Nat.mul_pos (by decide) h.nonempty) hi
  rw [time,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg h.positive,
    Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hb h.positive).trans h.weak

namespace Schedule

variable {S : Schedule A B W d} {G : Group Y Z A B W} {T : ℕ → ℕ → Scan.Level d}

def nodes (S : Schedule A B W d) (G : Group Y Z A B W) (P : Pair Y Z)
    (s D : ℝ) (j : ℕ) (T : ℕ → ℕ → Scan.Level d) (i : ℕ) :=
  S.tag G true P (time s D j i) (T i)

def interpolate (S : Schedule A B W d) (G : Group Y Z A B W) (P : Pair Y Z)
    (s D : ℝ) (z : ℂ) (j : ℕ) (T : ℕ → ℕ → Scan.Level d) :=
  sampled S.power D z j (S.nodes G P s D j T)

theorem Fits.grid (h : S.Fits b c r) (hg : G.Cost b)
    (hc : Group.Controlled true P G.value c) (hw : Grid s D r w z j)
    (ht : ∀ i ≤ 2*j,S.Run G true P (time s D j i) (T i))
    {E : Energy (Space A B W × Y × Z)} (he : E.mat = P.gain true G.value)
    (hp : 0 ≤ E.mat) :
    Realized S.power (S.interpolate G P s D z j T) E (s*z) (filterLoss j w S.loss) := by
  apply Channel.interpolate hp hw.positive hw.radius hw.target hw.enough hw.degree hw.nonempty h.scan
  · exact fun i hi => h.good hg hc (hw.small i hi) (ht i hi)
  intro i hi;rw [he]
  exact h.step hg hc (hw.small i hi) _

end Schedule


end JointAreaLaws.Field
