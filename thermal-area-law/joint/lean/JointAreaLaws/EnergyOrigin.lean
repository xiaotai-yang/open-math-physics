import JointAreaLaws.Units

/-!
A local term on the empty region is a scalar. Removing it leaves the
Gibbs state and both correlation functions unchanged. Its contribution
to log Z is explicit and need not satisfy any bound implied by J.
-/
noncomputable section
namespace JointAreaLaws
open Real Gibbs Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {D d R : ℕ} {Λ : Box D d} {b : ℝ} {X : Type} [Fintype X] [DecidableEq X]

theorem empty_matrix {M : Op Λ.Config} (hs : Λ.Supported ∅ M) (hh : M.IsHermitian) :
    ∃ c : ℝ,M = (c:ℂ) • (1:Op Λ.Config) := by
  obtain ⟨L,hL⟩ := hs
  let z : Λ.Basis ∅ := fun _ => 0
  have hu (a : Λ.Basis ∅) : a=z := by funext i;exact (notMem_empty _ i.property).elim
  let t := L z z
  have ht : L = t • (1:Op (Λ.Basis ∅)) := by
    ext i j
    rw [hu i,hu j,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
  have he : M = t • (1:Op Λ.Config) := by
    change M = Λ.alg ∅ L at hL
    rw [hL,ht,map_smul,map_one]
  rw [he] at hh
  let y : Λ.Config := fun _ => 0
  have hv := congrArg (fun P : Op Λ.Config => P y y) hh.eq
  simp only [Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,Complex.star_def] at hv
  have him := congrArg Complex.im hv
  simp only [Complex.conj_im] at him
  have ht' : t = t.re := Complex.ext (by simp) (by simp;linarith)
  exact ⟨t.re,he.trans (congrArg (· • (1:Op Λ.Config)) ht')⟩

theorem offset_gibbs [Nonempty X] (E : Energy X) (c : ℝ) :
    (offset E c).gibbs = E.gibbs := by
  unfold Energy.gibbs
  congr 1
  funext i
  rw [offset_Z,show (offset E c).E i = E.E i - c from rfl,
    neg_sub,sub_eq_add_neg,add_comm,Real.exp_add]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

namespace Box.Local
variable (H : Λ.Local R b)

def origin := Classical.choose (empty_matrix (H.support ∅) (H.hermitian ∅))

theorem origin_eq : H.term ∅ = (H.origin:ℂ) • (1:Op Λ.Config) :=
  Classical.choose_spec (empty_matrix (H.support ∅) (H.hermitian ∅))

def centered : Λ.Local R b where
  E := offset H.E H.origin
  term Z := H.term Z - (if Z=∅ then H.term ∅ else 0)
  total := by
    rw [offset_mat,← H.origin_eq,H.total,Finset.sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)]
  hermitian Z := by
    split
    · exact (H.hermitian Z).sub (H.hermitian _)
    exact (H.hermitian Z).sub Matrix.isHermitian_zero
  support Z := by
    by_cases hz : Z=∅
    · subst Z;simpa using (Supported.zero (Λ := Λ) ∅)
    simpa [hz] using H.support Z
  range Z hn := H.range Z (fun he => hn (by
    by_cases hz : Z=∅
    · subst Z;simp
    simp [hz,he]))
  strength x := by
    apply le_trans _ (H.strength x)
    refine le_of_eq (sum_congr rfl fun Z hz => ?_)
    have he := ne_empty_of_mem (mem_filter.mp hz).2
    rw [if_neg he,sub_zero]

theorem centered_empty : H.centered.term ∅ = 0 := by simp [centered]
theorem centered_term {Z : Λ.Region} (hz : Z ≠ ∅) : H.centered.term Z = H.term Z := by
  simp [centered,hz]

theorem centered_partition : log H.E.Z = log H.centered.E.Z - H.origin := by
  change _ = log (offset H.E H.origin).Z - _
  rw [offset_Z,log_mul H.E.Z_pos.ne' (exp_pos _).ne',log_exp,add_sub_cancel_right]

theorem centered_gibbs : H.centered.σ = H.σ := offset_gibbs H.E H.origin

theorem centered_root : H.centered.root = H.root := by rw [root,centered_gibbs];rfl

theorem centered_word (s : ℝ) (V : Op Λ.Config) :
    H.centered.probeWord s V = H.probeWord s V := by
  rw [H.centered.split_probe,H.split_probe,H.centered_gibbs]

theorem centered_static (V : Op Λ.Config) : H.centered.staticWord V = H.staticWord V := by
  rw [staticWord,staticWord,power,power,H.centered_gibbs]

theorem centered_otoc (s : ℝ) (V W : Op Λ.Config) :
    H.centered.otoc s V W = H.otoc s V W := by
  rw [H.centered.otoc_trace,H.otoc_trace,H.centered_word]

theorem centered_pair (s : ℝ) (V W : Op Λ.Config) :
    H.centered.twoPoint s V W = H.twoPoint s V W := by
  rw [H.centered.twoPoint_trace,H.twoPoint_trace,H.centered_word,H.centered_static]

end Box.Local
end JointAreaLaws
