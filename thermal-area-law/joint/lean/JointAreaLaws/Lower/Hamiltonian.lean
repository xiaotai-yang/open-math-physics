import JointAreaLaws.Lower.Extend
import JointAreaLaws.Lower.Incidence
import JointAreaLaws.Lower.Assembly

/-! The unscaled physical Hamiltonian and its uniform local bound. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ} [NeZero m]

abbrev Space (m n : ℕ) [NeZero m] := (chain m n).Config

open Classical in
def bad (z : Site m n) (v : Space m n) : ℝ :=
  if ∃ p, (chain m n).Agree (window z) v (code m n p) then 0 else 1

theorem bad_nonneg (z : Site m n) (v : Space m n) : 0 ≤ bad z v := by
  unfold bad;split <;> simp

@[simp] theorem bad_good (z : Site m n) (p : Good m n) : bad z (code m n p) = 0 := by
  unfold bad; exact if_pos ⟨p,fun _ _ => rfl⟩

theorem bad_illegal (v : Space m n) (hv : v ∉ Set.range (code m n)) : 1 ≤ ∑ z,bad z v := by
  classical
  have h := mt (local_code v) hv
  push Not at h
  obtain ⟨z,hz⟩ := h
  have he : bad z v = 1 := by
    unfold bad;exact if_neg (not_exists.mpr hz)
  exact he.symm.le.trans (single_le_sum (f := fun z => bad z v)
    (fun i _ => bad_nonneg _ _) (mem_univ z))

def check (z : Site m n) : Op (Space m n) := diagonal fun v => (bad z v : ℂ)

theorem check_local (z : Site m n) : (chain m n).Supported (window z) (check z) := by
  classical
  let π (v : Space m n) := (((chain m n).split (window z)).symm v).1
  let f (a : (chain m n).Basis (window z)) : ℂ := if ∃ p, a = π (code m n p) then 0 else 1
  have he : check z = diagonal (fun v => f (π v)) := by
    unfold check
    congr 1
    funext v
    simp only [f,π,bad,Box.agree_iff]
    split <;> simp
  rw [he]
  exact Rule.diagonal_local f

def piece : TermId m n → Op (Space m n)
  | .inl z => check z
  | .inr (e,g) => (g.device e).term

theorem piece_star (i : TermId m n) : (piece i)ᴴ = piece i := by
  rcases i with z | ⟨e,g⟩
  · simp [piece,check]
  exact Rule.term_star _

theorem piece_local (i : TermId m n) : (chain m n).Supported (region i) (piece i) := by
  rcases i with z | ⟨e,g⟩
  · exact check_local z
  exact g.device_local e

theorem piece_norm (i : TermId m n) : ‖piece i‖ ≤ 4 := by
  rcases i with z | ⟨e,g⟩
  · refine le_trans (b := 1) (Rule.diag_norm ?_) (by norm_num)
    intro v;unfold bad;split <;> simp
  exact Rule.term_norm _

def ham (m n : ℕ) [NeZero m] : Op (Space m n) := ∑ i : TermId m n, piece i

theorem ham_eq (m n : ℕ) [NeZero m] :
    ham m n = (∑ z : Site m n, check z) + ∑ e : Fin n, ∑ g : Cmd m, (g.device e).term := by
  simp only [ham,Fintype.sum_sum_type,Fintype.sum_prod_type,piece]

theorem ham_local (m n : ℕ) [NeZero m] {b β : ℝ} (hβ : 0 ≤ β) (hb : 132*β ≤ b) :
    ∃ H : (chain m n).Local 2 b, H.E.mat = (β:ℂ) • ham m n := by
  rw [ham,Finset.smul_sum]
  refine Box.assemble region (fun i : TermId m n => (β:ℂ) • piece i) 33
    (fun i => ?_) (fun i => (piece_local i).smul _) (fun i => window_range _) incidence
    (a := β*4) (fun i => ?_) (by positivity) (by norm_num;linarith)
  · simp only [conjTranspose_smul,piece_star,Complex.conj_ofReal,Complex.star_def]
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (piece_norm _) hβ

end JointAreaLaws.Lower.Tape
