import JointAreaLaws.EnergyOrigin

/-!
The bit cost of the energy origin. Two facts clarify the scope of
Corollary 2. The same machine gives the tensor outputs for every
Hamiltonian, with a known scalar correction to its log Z answer.
A numerical log Z answer with a fixed time budget is impossible if that
scalar can be arbitrarily large, even allowing arbitrary input encodings.
-/
noncomputable section
namespace JointAreaLaws
open Real Gibbs Finset Matrix Bits CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Bits.Machine

private theorem write_bound (a : Action) (w : Word) :
    (a.apply w).length ≤ w.length + 1 := by
  cases a <;> simp [Action.apply]
  omega

/-- A transition can write at most one output bit. -/
theorem output_size (P : Machine) {i o : Word} {n : ℕ}
    (h : P.Runs i o n) : o.length ≤ n := by
  obtain ⟨s,e,stop,rfl⟩ := h
  clear stop
  induction n generalizing s with
  | zero =>
    rw [run] at e
    cases Option.some.inj e
    simp [start]
  | succ n ih =>
    rw [run] at e
    cases he : P.run i n with
    | none => simp [he] at e
    | some a =>
      rw [he,Option.bind_some,next] at e
      cases ht : P.step a.1 (fun i => (a.2 i).head?) with
      | none => simp [ht] at e
      | some u =>
        rw [ht,Option.map_some] at e
        cases Option.some.inj e
        exact (write_bound _ _).trans (Nat.succ_le_succ (ih _ he))

private theorem answer_bound (T : ℕ) (read : Word → ℝ) :
    ∃ K : ℝ,∀ w : Word,w.length ≤ T → read w ≤ K := by
  induction T generalizing read with
  | zero =>
    refine ⟨read [],?_⟩
    intro w h
    simp only [Nat.le_zero,List.length_eq_zero_iff] at h
    exact h ▸ le_rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun w => read (false::w))
    obtain ⟨b,hb⟩ := ih (fun w => read (true::w))
    refine ⟨max (read []) (max a b),?_⟩
    intro w h
    cases w with
    | nil => exact le_max_left _ _
    | cons u l =>
      have hl : l.length ≤ n := Nat.le_of_succ_le_succ h
      cases u
      · exact le_max_of_le_right (le_max_of_le_left (ha l hl))
      · exact le_max_of_le_right (le_max_of_le_right (hb l hl))

end Bits.Machine

namespace Box.Local
variable {D d R : ℕ} {Λ : Box D d} {b : ℝ} (H : Λ.Local R b)

/-- Subtract a multiple of the identity on empty support only. -/
def shiftEmpty (c : ℝ) : Λ.Local R b where
  E := offset H.E c
  term Z := H.term Z - (if Z=∅ then (c:ℂ) • (1:Op Λ.Config) else 0)
  total := by
    rw [offset_mat,H.total,Finset.sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)]
  hermitian Z := by
    split
    · exact (H.hermitian Z).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
    exact (H.hermitian Z).sub Matrix.isHermitian_zero
  support Z := by
    apply (H.support Z).sub
    split
    · exact (Supported.one _).smul _
    exact Supported.zero _
  range Z hn := by
    by_cases hz : Z=∅
    · simp [InRange,hz]
    exact H.range Z (by simpa [hz] using hn)
  strength x := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (H.strength x)
    intro Z hz
    rw [if_neg (ne_empty_of_mem (mem_filter.mp hz).2),sub_zero]

/-- For an arbitrary decoder of the output bits and an arbitrary finite
time cap, a scalar shift defeats every numerical log Z estimate. The
input bits may even be chosen specifically for the shifted Hamiltonian. -/
theorem no_uniform_logZ (P : Machine) (read : Word → ℝ) (T : ℕ) (ε : ℝ) :
    ∃ G : Λ.Local R b, G.σ = H.σ ∧ (∀ Z,Z ≠ ∅ → G.term Z = H.term Z) ∧
      ∀ (i o : Word) (n : ℕ),n ≤ T → P.Runs i o n → ε < |read o - log G.E.Z| := by
  obtain ⟨K,hK⟩ := Bits.Machine.answer_bound T read
  let c := K+ε+1-log H.E.Z
  refine ⟨H.shiftEmpty c,offset_gibbs H.E c,fun Z h => by simp [shiftEmpty,h],?_⟩
  intro i o n hn he
  have ho := hK o ((P.output_size he).trans hn)
  change ε < |read o - log (offset H.E c).Z|
  rw [offset_Z,log_mul H.E.Z_pos.ne' (exp_pos c).ne',log_exp]
  exact lt_of_lt_of_le (by unfold c;linarith) (neg_le_abs _)

/-- In particular, no choice of a fixed exponent in the paper's
bit budget can cover unrestricted scalar shifts at this chain length. -/
theorem no_uniform_logZ_budget {Λ : Box 1 d} (G : Λ.Local R b)
    (P : Machine) (read : Word → ℝ) (u ε : ℝ) :
    ∃ F : Λ.Local R b, F.σ = G.σ ∧ (∀ Z,Z ≠ ∅ → F.term Z = G.term Z) ∧
      ∀ (i o : Word) (n : ℕ),BitBudget Λ.length n u → P.Runs i o n →
        ε < |read o - log F.E.Z| := by
  obtain ⟨F,hg,ht,h⟩ := G.no_uniform_logZ P read ⌈(Λ.length:ℝ)*exp u⌉₊ ε
  refine ⟨F,hg,ht,?_⟩
  intro i o n hn
  exact h i o n (Nat.cast_le.mp (le_trans hn (Nat.le_ceil _)))

end Box.Local

open Box.Local

/-- For arbitrary additive constants, the encoded train still describes
the normalized state. The machine prints a rational estimate of the
centered log partition function. Subtract the supplied energy origin
externally to recover log Z in the original convention. -/
theorem Input.heat_with_origin (d R : ℕ) (hr : 1 ≤ R) :
    ∃ (P : Machine) (a : ℕ) (K : ℝ),0 < K ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε : ℝ),0 < ε → ε < 1 →
    ∃ w,H.centered.Input (precision a Λ.length b 0 ε) (accuracy ε) w ∧
    ∃ (T : Train Λ) (z : ℚ) (n : ℕ),
      let u := K*(1+fastScale b (accuracyScale Λ.length ε))
      let Φ := Train.contract T.zeroIndex T.mps
      let σ := Train.contract (T.zeroIndex,T.zeroIndex) T.mpo
      P.Runs w (T.bits ++ rat z) n ∧ BitBudget Λ.length n u ∧
      log T.bond ≤ u ∧ log (Fintype.card (Fin T.bond × Fin T.bond)) ≤ u ∧
      matHsNorm Φ = 1 ∧ matHsNorm (Φ-H.root) ≤ ε/2 ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ trNorm (σ-H.σ.mat) ≤ ε ∧
      |((z:ℝ)-H.origin)-log H.E.Z| ≤ ε := by
  obtain ⟨P,a,K,hK,h⟩ := Input.full_heat d R hr
  refine ⟨P,a,K,hK,?_⟩
  intro b hb Λ H ε hε hu
  obtain ⟨w,hw⟩ := Input.inputs H.centered H.centered_empty (precision a Λ.length b 0 ε) (accuracy ε)
  obtain ⟨T,z,n,ho⟩ := h b hb Λ H.centered ε hε hu w hw
  refine ⟨w,hw,T,z,n,?_⟩
  dsimp only at ho ⊢
  rw [H.centered_root,H.centered_gibbs] at ho
  rw [H.centered_partition,sub_sub_sub_cancel_right]
  exact ho

end JointAreaLaws
