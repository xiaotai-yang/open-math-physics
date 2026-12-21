import JointAreaLaws.Lower.Orbits
import JointAreaLaws.Lower.AddressInformation

/-!
Thermal estimate on the registers. The auxiliary operator has log
partition function O(N) and is dominated by 8 N² times the path exchange
energy. This is the form needed before including the clock degrees of freedom.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real CkgGap Finset
open scoped Matrix.Norms.L2Operator

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def column (ρ : State I) (i : I) : I → ℂ := fun j => ρ.U j i

theorem norm_column (ρ : State I) (i : I) : mass (column ρ i) = 1 :=
  sum_col_unitary _ ρ.unit i

theorem mean_form (ρ : State I) (M : Op I) :
    (ρ.mean M).re = ∑ i, ρ.p i * form M (column ρ i) := by
  rw [ρ.mean_diag,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 1

theorem mean_mono (ρ : State I) {A B : Op I} (h : ∀ v, form A v ≤ form B v) :
    (ρ.mean A).re ≤ (ρ.mean B).re := by
  rw [mean_form,mean_form]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ρ.pos _)

theorem energy_mean (ρ : State I) {E : Energy I} (i : I) (h : ρ.U = E.U) :
    form E.mat (column ρ i) = E.E i := by
  have e : E.Uᴴ * (E.mat * E.U) = diagonal (fun j => (E.E j:ℂ)) := by
    rw [Energy.mat]
    simp only [Matrix.mul_assoc,E.star_mul_U,mul_one]
    rw [← Matrix.mul_assoc,E.star_mul_U,one_mul]
  have k := congrArg (fun X : Op I => (X i i).re) e
  simpa only [form,column,h,Matrix.mul_apply,conjTranspose_apply,dotProduct,mulVec,
    Pi.star_apply,diagonal_apply_eq,Complex.ofReal_re] using k

theorem pressure_compare [Nonempty I] (E F : Energy I) (h : ∀ v, form E.mat v ≤ form F.mat v) :
    log F.Z ≤ log E.Z := by
  have he := F.gibbs.entropy_nonneg E.gibbs E.faithful
  rw [F.entropy_gibbs E,State.mean_diff,Complex.sub_re] at he
  linarith [mean_mono F.gibbs h]

theorem pressure_trace [Nonempty I] (E : Energy I) :
    E.Z = (NormedSpace.exp (-E.mat)).trace.re := by
  have h := E.partition_mat
  rw [Gibbs.partition] at h
  rw [h,Complex.ofReal_re]

variable {N : ℕ}

theorem register_comparison [Nonempty C] (hn : Fintype.card C = N) {m : ℕ} (hm : N = 2^m) :
    ∃ E : Energy (Register N C), log E.Z ≤ 17*N ∧
      ∀ v, form E.mat v ≤ 8*(N:ℝ)^2 * form (pathEnergy N C 0 N) v := by
  obtain ⟨X,hx,_,hs,h⟩ := hierarchy (C := C) m 0 (N := N) (by omega) 1 zero_lt_one
  rw [← hm, show segment (N := N) 0 N = univ by ext i; simp [mem_segment]] at hs
  let E := Energy.ofHermitian X hx
  have e : E.mat = X := Energy.ofHermitian_mat _ _
  refine ⟨E,?_,?_⟩
  · apply (Real.log_le_iff_le_exp E.Z_pos).mpr
    rw [pressure_trace,e]
    exact smooth_trace hn hs
  · intro v; rw [e]; simpa only [mul_one,hm] using h v

theorem register_entropy [Nonempty C] (hn : Fintype.card C = N) {m : ℕ} (hm : N = 2^m)
    (ρ : State (Register N C)) :
    S ρ ≤ 17*N + 8*(N:ℝ)^2 * (ρ.mean (pathEnergy N C 0 N)).re := by
  obtain ⟨E,he,h⟩ := register_comparison hn hm
  have hh := ρ.entropy_nonneg _ E.faithful
  rw [E.entropy_formula] at hh
  have hu : (ρ.mean E.mat).re ≤ 8*(N:ℝ)^2 * (ρ.mean (pathEnergy N C 0 N)).re := by
    rw [mean_form,mean_form,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _) (ρ.pos _)
  rw [S]
  linarith

end JointAreaLaws.Lower
