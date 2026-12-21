import ThermalSeparability.Typical.Independent

/-! The entropy profiles for all copies of all cuts hold at the same
replication number. The output inequality requires only a lower bound
on the entropy of the larger marginal. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable [Nonempty A] [Nonempty B] {ρ : State (A × B)} {P : Powers.Site B}
  {δ ε x y : ℝ} {m : ℕ}

def prefixEntropy (ρ : State (A × B)) (P : Powers.Site B) :=
  S ((P.add A).red ρ)

def bufferEntropy (ρ : State (A × B)) (P : Powers.Site B) :=
  S (P.red (right ρ))

def residue (ρ : State (A × B)) (P : Powers.Site B) :=
  prefixEntropy ρ P - bufferEntropy ρ P

omit [Nonempty A] [Nonempty B] in
theorem buffer_nonneg (ρ : State (A × B)) (P : Powers.Site B) : 0 ≤ bufferEntropy ρ P := by
  let σ := P.red (right ρ)
  exact neg_nonneg.mpr (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (σ.pos i) (log_nonpos (σ.pos i) (σ.prob_le_one i)))

omit [Nonempty B] in
theorem block_front (h : Ready ((P.add A).red ρ) m δ ε) :
    Profile (((parallel m P).add (Fin m → A)).red (blockState m ρ)) m (prefixEntropy ρ P) δ ε := by
  let u := (parallelProof m P).add (Equiv.refl (Fin m → A))
  exact h.apply _ u.l (u.red _ rfl)

omit [Nonempty A] [Nonempty B] in
theorem block_back (h : Ready (P.red (right ρ)) m δ ε) :
    Profile ((parallel m P).red (right (blockState m ρ))) m (bufferEntropy ρ P) δ ε := by
  let u := parallelProof m P
  have h' : ((many m (right ρ)).relabel (Equiv.refl _)).mat = (right (blockState m ρ)).mat := by
    rw [State.relabel_mat]
    exact block_right ρ m
  exact h.apply _ u.l (u.red _ h')

omit [Nonempty B] in
theorem block_small (h : Ready (((P.add A).skip A).red (output ρ)) m δ ε)
    (hx : x ≤ residue ρ P) :
    Quiet ((((parallel m P).add (Fin m → A)).skip (Fin m → A)).red (output (blockState m ρ)))
      (m*(bufferEntropy ρ P+x-2*δ)) ε := by
  let u := ((parallelProof m P).add (Equiv.refl (Fin m → A))).skip (Equiv.refl (Fin m → A))
  have hv := h.apply _ u.l (u.red _ (block_output m ρ))
  refine quiet_weaken hv.2 (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (Nat.cast_nonneg m))
  rw [S_congr (output_small ρ (P.add A))]
  change _ ≤ prefixEntropy ρ P
  unfold residue at hx
  linarith

omit [Nonempty B] in
theorem block_big (h : Ready (((P.add A).add A).red (output ρ)) m δ ε)
    (hx : x ≤ residue ρ P) :
    Quiet ((((parallel m P).add (Fin m → A)).add (Fin m → A)).red (output (blockState m ρ)))
      (m*(bufferEntropy ρ P+(x+S (right ρ)-S ρ)-2*δ)) ε := by
  let u := ((parallelProof m P).add (Equiv.refl (Fin m → A))).add (Equiv.refl (Fin m → A))
  have hv := h.apply _ u.l (u.red _ (block_output m ρ))
  refine quiet_weaken hv.2 (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (Nat.cast_nonneg m))
  refine le_trans ?_ (output_big ρ (P.add A))
  unfold residue prefixEntropy at hx
  linarith

omit [Nonempty B] in
theorem block_ordered {L : List ℕ} {p : ℕ → Powers.Site B} (h : ordered p L) (m : ℕ) :
    ordered (fun i => parallel m (p i)) L :=
  List.Pairwise.imp (fun v => (parallelProof _ _).before (parallelProof _ _) v) h

theorem together_ready (R : ℕ → Type) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (σ : ∀ i, State (R i)) (L : List ℕ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i ∈ L, Ready (σ i) m δ ε := by
  induction L with
  | nil => exact Eventually.of_forall (by simp)
  | cons i L ih =>
    filter_upwards [ih,eventually_ready (σ i) hd he] with m hm hi
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact hi
    exact hm _ e

def Expense (ρ : State (A × B)) (p : ℕ → Powers.Site B) (L : List ℕ) (K : ℝ) :=
  ∀ m : ℕ, Budget (L.map (rails (Fin m → A) (fun i => parallel m (p i))))
    (sndOp _ _ ((blockState m ρ).eval log)) (m*K)

end ThermalSeparability.Typical
