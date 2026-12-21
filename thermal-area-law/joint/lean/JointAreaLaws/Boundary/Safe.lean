import JointAreaLaws.Boundary.Wings

/-! A local bound for each external leg and for each core output, including the inactive and interpolated branches. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel
variable {X Y Z J K : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype J] [DecidableEq J] [Fintype K] {n d m : ℕ} [NeZero d] {c b : ℝ}

structure Safe (n : ℕ) (P : Data d J X Y Z) (c : ℝ) : Prop where
  one : 1 ≤ c
  mid : ∀ j,‖P.center j‖ ≤ c
  left : ∀ j,Bound history ((P.first j).forward n) c
  right : ∀ j,Bound history ((P.last j).backward n) c

theorem history_one (m : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    Bound history (1:Op (Fin m → Y)) 1 :=
  atom ⟨fun _ => 1,by simp,tensor_one.symm⟩

omit [Fintype J] in
theorem safe_absent (j : J) (hc : 1 ≤ c) : Safe n (Data.absent d j : Data d J X Y Z) c := by
  refine ⟨hc,?_,?_,?_⟩
  · intro k;by_cases h : j = k
    · simpa [Data.absent,h]
    simpa [Data.absent,h] using zero_le_one.trans hc
  · intro k;simp only [Data.absent,Leg.forward_idle]
    exact (history_one _ _).mono hc
  intro k;simp only [Data.absent,Leg.backward_idle]
  exact (history_one _ _).mono hc

omit [Fintype J] in
theorem Safe.select {P : Data d J X Y Z} (h : Safe n P c) (j : J) (a : Bool) :
    Safe n (Loop.select P j a) c := by
  cases a
  · exact h
  exact safe_absent _ h.one

omit [Nonempty X] [Nonempty Y] [Nonempty Z] [Fintype J] [DecidableEq J] [Fintype K] [NeZero d] in
theorem safe_combine {P : K → Data d J X Y Z} (h : ∀ i,Safe n (P i) c)
    {f : K → ℂ} (hf : ∀ i, ‖f i‖ ≤ b) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Safe n (Data.combine f P) (b*c) := by
  have hl := one_le_mul_of_one_le_of_one_le hb hc
  have he : c ≤ b*c := le_mul_of_one_le_left (zero_le_one.trans hc) hb
  refine ⟨hl,?_,fun j => ((h j.1).left _).mono he,fun j => ((h j.1).right _).mono he⟩
  intro j
  rw [Data.combine,norm_smul]
  exact mul_le_mul (hf _) ((h _).mid _) (norm_nonneg _) (zero_le_one.trans hb)

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] {k : ℕ} {W : Fin k → Type}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {Q : Node d (Space A B W) Y Z} {t u v δ ε : ℝ}

omit [Nonempty Y] [Nonempty Z] in
theorem node_safe (h : Q.Good n t u v δ) (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε)
    (hc : 1 ≤ c) (hm : Fintype.card (Space A B W)*exp (ticks n*(u+v+t)) ≤ c)
    (hl : exp (ticks n*u) ≤ c) (hr : exp (ticks n*v) ≤ c) : Safe n (Q.data n) c := by
  obtain ⟨ha,hd,_⟩ := Scan.compression h.scan h.transfer h.bound h.left h.right hb
  refine ⟨hc,fun j => (h.local_bound hb j).trans hm,?_,?_⟩
  · intro j
    exact (wing_bound j.1 h.left h.begin_norm (col_bound ha _)).mono hl
  intro j
  have he : len (fun a => conjugate (Scan.right Q.T n) a j.2) ≤ 1 :=
    (len_star (fun a => Scan.right Q.T n a j.2)).trans_le (col_bound hd _)
  exact (wing_bound j.2 h.right h.end_norm he).mono hr


end JointAreaLaws.Boundary
