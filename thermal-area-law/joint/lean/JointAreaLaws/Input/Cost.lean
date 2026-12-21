import JointAreaLaws.Input.Job

/-! Converting polynomial local work and linearly many visits to the exact bit-machine runtime in the two corollaries. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {M : Mode} {d R k : ℕ}
def Mode.price (M : Mode) (q : ℕ) := (2*(q:ℝ)+1)*(10*factor M.a M.c+2)
theorem Mode.positive (M : Mode) (q : ℕ) : 0 < M.price q :=
  mul_pos (by positivity) (by linarith [M.factor_min])

namespace Job
variable (j : Job M d R k)

def scale := M.rate j.b j.s j.x
theorem scale_pos : 0 < j.scale := lt_of_lt_of_le (by norm_num) j.rate_min

theorem local_cost (q : ℕ) :
    ((j.r:ℝ)+2)^q ≤ exp (2*q*(j.u:ℝ)) := by
  have ht : (j.r:ℝ)+2 ≤ exp (2*(j.u:ℝ)) := add_exp j.r_le (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
    (by linarith [j.width]) (by linarith [j.width])
  exact power_exp ht (by positivity) _ (by linarith)

theorem runtime {t q : ℕ} (ht : t ≤ (j.n+1)*(j.r+2)^q) :
    BitBudget j.n t (M.price q*j.scale) := by
  have he : (j.n:ℝ)+1 ≤ j.n*exp j.u := by
    have hm := mul_le_mul_of_nonneg_left (bound_exp (by linarith [j.width] :
      (2:ℝ) ≤ 1+j.u)) (Nat.cast_nonneg j.n)
    linarith [j.nbig]
  have hv : (t:ℝ) ≤ ((j.n:ℝ)+1)*((j.r:ℝ)+2)^q := by exact_mod_cast ht
  apply hv.trans
  apply (mul_le_mul he (j.local_cost q) (by positivity) (by positivity)).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,Mode.price,scale]
  linarith [j.rate,mul_le_mul_of_nonneg_left j.rate (Nat.cast_nonneg (α := ℝ) q)]

theorem charge {N q : ℕ} (ht : N ≤ (j.r+2)^q) : log N ≤ M.price q*j.scale := by
  by_cases he : N = 0
  · rw [he,Nat.cast_zero,log_zero];exact (mul_pos (M.positive q) j.scale_pos).le
  have hv : (N:ℝ) ≤ ((j.r:ℝ)+2)^q := by exact_mod_cast ht
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply (hv.trans (j.local_cost q)).trans
  rw [exp_le_exp,Mode.price,scale]
  linarith [j.width,j.rate,mul_le_mul_of_nonneg_left j.rate (Nat.cast_nonneg (α := ℝ) q)]

end Job

variable {I : Type} (f : I → Job M d R k) {X Y : I → Word} {N : I → ℕ}

/-- The same finite machine and overhead constant for all sizes, temperatures, and admissible inputs. -/
theorem compile
    (h : Pass (fun i => (f i).r) (fun i => (f i).n) X Y)
    (hx : Room (fun i => (f i).r) (fun i => (f i).n) X)
    (hs : Small (fun i => (f i).r) N) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧ ∀ i,∃ t,
      P.Runs (X i) (Y i) t ∧ BitBudget (f i).n t (K*(f i).scale) ∧
        log (N i) ≤ K*(f i).scale := by
  obtain ⟨P,a,ha⟩ := h.machine hx
  obtain ⟨b,hb⟩ := hs
  refine ⟨P,M.price (a+b),M.positive _,fun i => ?_⟩
  obtain ⟨t,ht,hp⟩ := ha i
  exact ⟨t,ht,(f i).runtime (hp.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega)))),(f i).charge ((hb i).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))⟩

def raw (f : I → Job M d R k) := Tape.encoded (fun i => (f i).r) (fun i => (f i).n)
  (fun i => (f i).run) (job_valid f).room
def heatTape (f : I → Job M d R k) := Tape.encoded (fun i => (f i).r) (fun i => (f i).n)
  (fun i => (f i).chain) (chain_valid f).room

theorem compile_run (h : Pass (raw f).r (raw f).n (raw f).data Y) (hs : Small (raw f).r N) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧ ∀ i,∃ t,
      P.Runs (Run.wire (f i).run) (Y i) t ∧ BitBudget (f i).n t (K*(f i).scale) ∧
        log (N i) ≤ K*(f i).scale :=
  compile f (((job_valid f).parse (size_n f)).trans h) ((job_valid f).input (size_n f)) hs

theorem compile_heat (h : Pass (heatTape f).r (heatTape f).n (heatTape f).data Y)
    (hs : Small (heatTape f).r N) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧ ∀ i,∃ t,
      P.Runs (Chain.wire (f i).chain) (Y i) t ∧ BitBudget (f i).n t (K*(f i).scale) ∧
        log (N i) ≤ K*(f i).scale :=
  compile f (((chain_valid f).parse (size_n f)).trans h) ((chain_valid f).input (size_n f)) hs


end JointAreaLaws.Input
