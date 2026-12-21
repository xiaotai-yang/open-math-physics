import JointAreaLaws.Links.Network

/-! Relative entropy and the full entropy of the installed wires,
by induction on the chosen subset. -/
noncomputable section
namespace JointAreaLaws.Wire.Network
open Gibbs Matrix Real Finset Equiv
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
  (L : Network I X) {t ε : ℝ} {s : Finset I} {i : I}
  {K : Energy X} {D : Energy (X × L.paths s)}

omit [Nonempty X] in
theorem hermitian_next (hi : i ∉ s) (hd : D.mat = L.matrix t s) :
    (L.matrix t (insert i s)).IsHermitian := by
  have ha : (L.remainder t s i).IsHermitian := by
    rw [L.inactive t hi,← sub_eq_iff_eq_add] at hd
    rw [← hd]
    exact D.hermitian.sub (((L.ends s i).target_adj _).smul (by simp [IsSelfAdjoint]))
  have hb : (renameOp (peel L.path X hi) (L.matrix t (insert i s))).IsHermitian := by
    rw [L.installed t hi]
    exact (embed_hermitian (leftOp _ _) ha).add
      (((L.ends s i).wire_h _ _).smul (by simp [IsSelfAdjoint]))
  have h := embed_hermitian (renameOp (peel L.path X hi).symm) hb
  have he : ∀ M : Op (X × L.paths (insert i s)),
      renameOp (peel L.path X hi).symm (renameOp (peel L.path X hi) M) = M := by
    intro M
    change (M.submatrix _ _).submatrix _ _ = M
    simp [submatrix_submatrix];rfl
  rwa [he] at h

def estimate (ε t : ℝ) (r : I → ℝ) (i : I) := charge (L.n i) (L.w i) ε t (r i)

theorem incremental (r : I → ℝ) (ht : 0 ≤ t) (he : ε ≤ 1/4)
    (hu : ∀ i,Line.error (L.n i) (L.w i) ≤ ε)
    (hK : K.mat = L.virtual t)
    (hn : ∀ (s : Finset I) i, i ∉ s → (L.ends s i).Near (L.remainder t s i) (r i))
    (S : Finset I) :
    ∃ H : Energy (X × L.paths S),H.mat = L.matrix t S ∧
      ∀ ρ : State (X × L.paths S),
      (left ρ).entropy K.gibbs + JointAreaLaws.S (right ρ) ≤
        ρ.entropy H.gibbs + ∑ i ∈ S,L.estimate ε t r i := by
  induction S using Finset.induction_on with
  | empty =>
    rw [start,← hK,sum_empty]
    haveI : Subsingleton (L.paths ∅) :=
      ⟨fun _ _ => funext fun a => False.elim (notMem_empty _ a.property)⟩
    exact empty_paths K
  | insert i s hi ih =>
    obtain ⟨D,hd,ih⟩ := ih
    let H := Energy.ofHermitian _ (L.hermitian_next hi hd)
    have hH : H.mat = L.matrix t (insert i s) := Energy.ofHermitian_mat _ _
    refine ⟨H,hH,?_⟩
    rw [sum_insert hi]
    apply add_path (merge L.path hi) K D H ih
    have hp : D.mat = L.remainder t s i + (t:ℂ) • (L.ends s i).target (L.w i) :=
      hd.trans (L.inactive t hi)
    have hq : (H.relabel (peel L.path X hi)).mat = L.remainder t s i ⊗ₖ (1:Op (L.path i)) +
        (t:ℂ) • (L.ends s i).wire (L.line i) (L.w i) := by
      rw [Energy.relabel_mat,hH]
      exact L.installed t hi
    exact Ends.one_wire (L.line i) (hn s i hi) ht (hu i) he hp hq

end JointAreaLaws.Wire.Network
