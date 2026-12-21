import JointAreaLaws.Field.Local

/-! Uniform numerical conditions for constructing all interpolation nodes at a single group of the chain. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Step Channel Process
variable {A B Y Z : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {k d n m : ℕ} [NeZero d]
    {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {soft : Bool} {P : Pair Y Z} {t u b c q δ ε r x : ℝ} {z : ℂ}

structure Schedule (A B : Type) (W : Fin k → Type) (d : ℕ) where
  left : Side.Alpha A ↪ Fin d
  right : Side.Alpha B ↪ Fin d
  weight : ℝ
  budget : ℝ
  ends : ℝ
  threshold : ℝ
  initial : ℝ
  power : ℕ
  rank : ℕ

namespace Schedule
variable (S : Schedule A B W d) (G : Group Y Z A B W)

def width := 2*S.weight^2 + S.budget
def loss := localLoss S.power S.budget S.ends S.ends S.initial S.width
def tag (soft : Bool) (P : Pair Y Z) (z : ℂ) (T : ℕ → Scan.Level d) :=
  Step.build S.left S.right (G.U soft P) (G.V P) G.core (-z) S.weight T

structure Fits (S : Schedule A B W d) (b c r : ℝ) : Prop where
  positive : 0 < S.weight
  budget : r*b ≤ S.budget
  split : r*(b+c) ≤ S.weight^2
  left : Fintype.card (A × A)*S.weight^2 ≤ S.ends
  right : Fintype.card (B × B)*S.weight^2 ≤ S.ends
  scan : Scan.Budget (Space A B W) k S.power d S.rank
    (S.ends+S.ends+S.budget) S.threshold S.initial

def Run (soft : Bool) (P : Pair Y Z) (z : ℂ) (T : ℕ → Scan.Level d) :=
  Scan.Valid (S.tag G soft P z T).start T S.threshold S.power

variable {S G} {T : ℕ → Scan.Level d}

omit [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z] [NeZero d] [∀ (i : Fin k), Nonempty (W i)] in
theorem Fits.exists_run (h : S.Fits b c r) (G : Group Y Z A B W) (soft : Bool) (P : Pair Y Z)
    (z : ℂ) : ∃ T,S.Run G soft P z T :=
  Step.scan_exists _ _ _ _ _ _ _ h.scan.threshold _

omit [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z] [NeZero d] [∀ (i : Fin k), Nonempty (W i)] in
theorem Fits.steps (h : S.Fits b c r) (hg : G.Cost b)
    (hc : Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r) :
    ‖-z‖*mass G.core ≤ S.budget ∧ ‖-z‖*‖G.U soft P‖ ≤ S.weight^2 ∧
    ‖-z‖*‖G.V P‖ ≤ S.weight^2 := by
  rw [norm_neg]
  have hr := (norm_nonneg z).trans hz
  obtain ⟨hu,hv⟩ := hg.ends hc
  exact ⟨(mul_le_mul hz hg.links (mass_pos _) hr).trans h.budget,
    (mul_le_mul hz hu (norm_nonneg _) hr).trans h.split,
    (mul_le_mul hz hv (norm_nonneg _) hr).trans h.split⟩

omit [NeZero d] in
theorem Fits.good (h : S.Fits b c r) (hg : G.Cost b)
    (hc : Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r)
    (ht : S.Run G soft P z T) :
    (S.tag G soft P z T).Good S.power S.budget S.ends S.ends S.threshold := by
  obtain ⟨ha,hu,hv⟩ := h.steps hg hc hz
  exact Step.build_good S.left S.right hg.local_core h.positive ha hu hv h.left h.right ht

omit [NeZero d] in
theorem Fits.step (h : S.Fits b c r) (hg : G.Cost b)
    (hc : Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r) (T : ℕ → Scan.Level d) :
    Expansion (S.tag G soft P z T).gate ((-z) • P.gain soft G.value) S.width := by
  obtain ⟨ha,hu,hv⟩ := h.steps hg hc hz
  rw [G.charge]
  exact Step.build_expansion S.left S.right hg.local_core h.positive ha hu hv T

theorem Fits.single (h : S.Fits b c r) (hg : G.Cost b)
    (hc : Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r)
    (ht : S.Run G soft P z T) {E : Energy (Space A B W × Y × Z)}
    (he : E.mat = P.gain soft G.value) :
    Realized S.power ((S.tag G soft P z T).data S.power) E z S.loss :=
  Channel.direct (h.good hg hc hz ht) h.scan (by rw [he];exact h.step hg hc hz T)

end Schedule


end JointAreaLaws.Field
