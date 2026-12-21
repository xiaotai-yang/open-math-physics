import JointAreaLaws.Field.Grid

/-! Geometric and numerical conditions on a chain of groups. A uniform budget controls every choice of boundary potentials in the prescribed ball. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Step Channel Process
variable {I A B Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {k d n j : ℕ} [NeZero d] {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    [∀ i,Nonempty (W i)] {P : I → Pair Y Z} {b c r D w s a x η : ℝ} {z : ℂ}
    {H : Line I (Space A B W) Y Z} {M : I → Group Y Z A B W} {soft : Bool}

structure Layout (H : Line I (Space A B W) Y Z) (M : I → Group Y Z A B W) (b : ℝ) : Prop where
  realize : ∀ i,H.site i = (M i).value
  local_cost : ∀ i,(M i).Cost b
  crossing : ∀ i,‖H.edge i‖ ≤ b

def Limit (H : Line I (Space A B W) Y Z) (soft : Bool) (P : I → Pair Y Z) (c : ℝ) :=
  ∀ i,Group.Controlled soft (P i) (H.site i) c

omit [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem legal_zero : Legal (fun _ : I => Pair.zero Y Z) :=
  fun _ => ⟨isHermitian_zero,isHermitian_zero⟩

namespace Layout

omit [Fintype I] [DecidableEq I] in
theorem limit (h : Layout H M b) (hp : Legal P) (hs : Bounded P a)
    (hc : log (Fintype.card (Space A B W × Y × Z))+3*b+3*a ≤ c) :
    Limit H soft P c := by
  intro i
  rw [h.realize]
  exact Group.controlled _ (h.local_cost i) (hp i) (hs i) (by rw [← h.realize];exact H.good _) hc

omit [Fintype I] [DecidableEq I] [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z] [∀ (i : Fin k), Nonempty (W i)] in
theorem limit_weak (h : Layout H M b) : Limit H false (fun _ => Pair.zero Y Z) 0 := by
  intro i;rw [h.realize];exact Group.weak

omit [Fintype I] [DecidableEq I] [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z] [∀ (i : Fin k), Nonempty (W i)] in
theorem shifted_norm (h : Layout H M b) (hc : Limit H soft P c) (i : I) :
    ‖H.shifted soft P i‖ ≤ b+2*c := by
  unfold Line.shifted
  exact (norm_add_le _ _).trans (add_le_add (h.crossing i) ((Search.norm_combine _ _).trans
    ((add_le_add (hc i).2 (hc (H.p i)).1).trans_eq (two_mul c).symm)))

omit [Fintype I] [DecidableEq I] [Nonempty Y] [Nonempty Z] in
theorem tag_norm (h : Layout H M b) (hp : Legal P) (hc : Limit H soft P c) (i : I) :
    ‖(H.tag soft hp i).mat‖ ≤ 3*b+2*c := by
  rw [Line.tag_mat,Line.charge,Pair.gain,Pair.deleted]
  apply (norm_sub_le _ _).trans
  have hu := (h.local_cost i).norm
  rw [← h.realize] at hu
  exact add_le_add hu ((embed_norm _ _).trans ((Search.norm_combine _ _).trans
    ((add_le_add (hc i).1 (hc i).2).trans_eq (two_mul c).symm)))

def Gates (H : Line I (Space A B W) Y Z) (soft : Bool) (P : I → Pair Y Z) (z : ℂ) :=
  euler (H.shifted soft P) z

theorem circuit (h : Layout H M b) (hp : Legal P) (hc : Limit H soft P c)
    (hb : Fintype.card I*(‖z‖*(4*b+4*c)) ≤ x) (hn : 0 < n) (ht : 0 < z.re)
    (ht' : n*z.re < 1) (he : stepLoss x ≤ η) :
    Process.Circuit (buffer (Space A B W) (pairGates H.p (Gates H soft P z)))
      (H.tag soft hp) (H.energy soft hp) z n x η :=
  Step.circuit (H.total_eq soft hp)
    (fun i => mul_le_mul_of_nonneg_left (h.shifted_norm hc i) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (h.tag_norm hp hc i) (norm_nonneg _))
    (le_trans (le_of_eq (by ring)) hb) hn ht ht' he

variable {S : Schedule A B W d}

omit [Fintype I] [DecidableEq I] in
theorem grid (h : Layout H M b) (hp : Legal P) (hc : Limit H true P c)
    (hf : S.Fits b c r) (hw : Grid s D r w z j)
    (T : I → ℕ → ℕ → Scan.Level d)
    (ht : ∀ i,∀ l ≤ 2*j,S.Run (M i) true (P i) (time s D j l) (T i l)) (i : I) :
    Realized S.power (S.interpolate (M i) (P i) s D z j (T i)) (H.tag true hp i) (s*z)
      (filterLoss j w S.loss) := by
  have hl := hc i
  rw [h.realize] at hl
  exact hf.grid (h.local_cost i) hl hw (ht i) (by rw [Line.tag_mat,Line.charge,h.realize])
    (H.tag_pos hp i)

omit [Fintype I] [DecidableEq I] in
theorem single (h : Layout H M b) (hp : Legal P) (hc : Limit H soft P c)
    (hf : S.Fits b c r) (hz : ‖z‖ ≤ r)
    (T : I → ℕ → Scan.Level d)
    (ht : ∀ i,S.Run (M i) soft (P i) z (T i)) (i : I) :
    Realized S.power ((S.tag (M i) soft (P i) z (T i)).data S.power) (H.tag soft hp i) z S.loss := by
  have hl := hc i
  rw [h.realize] at hl
  exact hf.single (h.local_cost i) hl hz (ht i) (by rw [Line.tag_mat,Line.charge,h.realize])

end Layout


end JointAreaLaws.Field
