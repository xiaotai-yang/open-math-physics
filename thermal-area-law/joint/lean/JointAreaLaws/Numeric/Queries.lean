import JointAreaLaws.Numeric.Accuracy
import JointAreaLaws.Segment.Grouped

/-! Rational conditional queries and the same log-partition calculation on the final optimized chain. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Conditioning Loop
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {P : I → Field.Pair Y Z} {H : Line I X Y Z} {w ε γ : ℝ}

def penalty (q : ℕ) : ℝ := (2^q:ℝ)⁻¹

theorem penalty_pos (q : ℕ) : 0 < penalty q := by unfold penalty;positivity
theorem penalty_le (q : ℕ) : penalty q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

def taxApprox (X : Type) [Fintype X] (q h : ℕ) :=
  binaryLog h (Fintype.card X) (-((2*q:ℕ):ℤ))

theorem tax_error (X : Type) [Fintype X] [Nonempty X] (q h : ℕ) :
    |(taxApprox X q h:ℝ)-log (tax X (penalty q))| ≤
      (2*(q:ℝ)+digits (Fintype.card X)+1)/2^h := by
  have he := binary_bound h (Fintype.card_pos (α := X)) (-((2*q:ℕ):ℤ))
  rw [_root_.zpow_neg,zpow_natCast,Nat.mul_comm 2,pow_mul,← inv_pow,Int.natAbs_neg,
    Int.natAbs_natCast,Nat.cast_mul,Nat.cast_ofNat] at he
  simpa only [taxApprox,tax,penalty,Nat.cast_mul,Nat.cast_ofNat,mul_comm] using he

def query (mesh score offset : ℚ) : ℤ := ⌊(score-offset)/mesh^2 + 1/2⌋

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem query_eq (q : Params Y Z) {mesh : ℚ} (hm : q.mesh = mesh) (score offset : ℚ) :
    query mesh score offset = q.quantize ((score:ℝ)-offset) := by
  rw [query,Params.quantize,hm,← Rat.floor_cast (α := ℝ)]
  push_cast;rfl

theorem correct {q : Params Y Z} (hq : q.Valid) {P : I → Field.Pair Y Z}
    (hp : Legal P) {mesh : ℚ} (hm : q.mesh = mesh) (i : I)
    (f : Params.Index Y Z → ℚ)
    {offset : ℚ} (h0 : |(offset:ℝ)-log (tax X w)| ≤ q.mesh^2/4)
    (hf : ∀ v,(q.fields v).small (2*q.bound+1) →
      let h := update_legal hp (q.fields_h v) i
      |(f v:ℝ)-log (Process.total w (H.energy true h) (upper {i}))| ≤ q.mesh^2/4) :
    q.queries H w P i (fun v => query mesh (f v) offset) := by
  simp only [query_eq q hm]
  refine Params.queries_of_numeric hq.pos (fun v => (f v:ℝ)-offset) ?_
  intro v hv
  have hh := hf v hv
  rw [upper_single] at hh
  rw [no,weight_eq H w (update_legal hp (q.fields_h v) i)]
  change |log (Process.total w _ (Flags.marked i)) - _ - _| ≤ _
  rw [abs_le] at hh h0 ⊢
  constructor <;> linarith

theorem logZ_estimate {E : Energy (I → X × Y × Z)}
    (he : E.mat = H.base) (hp : Legal P)
    (hf : Flags.mass (Conditioning.weight H w P) ≤
      (1+ε)*Conditioning.weight H w P ∅)
    (hε : 0 ≤ ε) {z : ℚ}
    (hz : |(z:ℝ) - log (Process.total w (H.energy true hp) (upper ∅))| ≤ γ) :
    |(z:ℝ) - log E.Z| ≤ γ+ε := by
  have ht : log (H.energy true hp ∅).Z = log E.Z := by
    rw [← Stitch.logZ,← Stitch.logZ,Line.bare,he]
  rw [upper_empty] at hz
  rw [weight_eq H w hp,Flags.weight_empty] at hf
  change Process.total w (H.energy true hp) univ ≤ _ at hf
  have hl := H.total_lower hp true w
  have h₁ := log_le_log (Energy.Z_pos _) hl
  have h₂ := log_le_log ((Energy.Z_pos _).trans_le hl) hf
  rw [log_mul (by positivity) (Energy.Z_pos _).ne'] at h₂
  rw [abs_le] at hz ⊢
  constructor <;> linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+ε)]


end JointAreaLaws.Numeric
