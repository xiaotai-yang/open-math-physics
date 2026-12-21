import JointAreaLaws.Step.Embed

/-! A uniform gate constructor using only the local matrices, a list of link coefficients and a choice of compression bases. -/
noncomputable section
namespace JointAreaLaws.Step
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process Channel
variable {d k n : ℕ} [NeZero d] {A B X Y : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {W : Fin k → Type} [∀ i,Fintype (W i)]
    [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {L : Terms (Space A B W)} {z : ℂ} {t u v q δ : ℝ} {U : Op (X × A)} {V : Op (Y × B)}

def build (f : Side.Alpha A ↪ Fin d) (g : Side.Alpha B ↪ Fin d) (U : Op (X × A)) (V : Op (Y × B))
    (L : Terms (Space A B W)) (z : ℂ) (q : ℝ) (T : ℕ → Scan.Level d) :=
  node (Side.pad f (Side.split U z q)) (Side.pad g (Side.split V z q)) L z T

variable (f : Side.Alpha A ↪ Fin d) (g : Side.Alpha B ↪ Fin d)

omit [NeZero d] in
theorem build_expansion (h : Local L) (hq : 0 < q) (ht : ‖z‖*mass L ≤ t)
    (hu : ‖z‖*‖U‖ ≤ q^2) (hv : ‖z‖*‖V‖ ≤ q^2) (T : ℕ → Scan.Level d) :
    Expansion (build f g U V L z q T).gate (z • piece U V (mat L)) (2*q^2+t) := by
  have hl := (Expansion.euler (U := z • U) (x := q^2) (by rwa [norm_smul])).embed (attachL Y B W)
  have hr := (Expansion.euler (U := z • V) (x := q^2) (by rwa [norm_smul])).embed (attachR X A W)
  have hm := ((h.expansion z).enlarge ht).embed (leftOp _ (X × Y))
  rw [build,node_gate,Side.pad_val,Side.pad_val,Side.split_value U _ hq,Side.split_value V _ hq,
    piece,smul_add,smul_add,← map_smul,← map_smul,← map_smul,two_mul]
  exact (hl.mul hr).mul hm

omit [NeZero d] in
theorem build_good (h : Local L) (hq : 0 < q) (ht : ‖z‖*mass L ≤ t)
    (hu : ‖z‖*‖U‖ ≤ q^2) (hv : ‖z‖*‖V‖ ≤ q^2)
    (hu' : Fintype.card (A × A)*q^2 ≤ u) (hv' : Fintype.card (B × B)*q^2 ≤ v)
    {T : ℕ → Scan.Level d} (hs : Scan.Valid (build f g U V L z q T).start T δ n) :
    (build f g U V L z q T).Good n t u v δ := by
  have hl := (Side.split_valid U z hq hu hu').pad f
  have hr := (Side.split_valid V z hq hv hv').pad g
  have he := h.controlled z hl.r hr.r
  refine ⟨hs,?_,fun a b => (he.2 a b).trans (exp_le_exp.mpr ht),hl.w,hr.w,hl.l,hr.l⟩
  obtain ⟨ι,hi,P,a,b,w,ha,hb,hc,hd⟩ := he.1
  exact ⟨ι,hi,P,a,b,w,ha,hb,hc.trans (exp_le_exp.mpr ht),hd⟩

omit [NeZero d] [Nonempty A] [Nonempty B] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [∀ (i : Fin k), Nonempty (W i)] in
theorem scan_exists (L : Terms (Space A B W)) (U : Op (X × A)) (V : Op (Y × B))
    (z : ℂ) (q : ℝ) (hd : 0 < δ) (n : ℕ) :
    ∃ T,Scan.Valid (build f g U V L z q T).start T δ n := by
  let T : ℕ → Scan.Level d := fun _ => ⟨0,0⟩
  obtain ⟨T',h⟩ := Scan.run_exists (build f g U V L z q T).start hd n
  exact ⟨T',h⟩

omit [Nonempty X] [Nonempty Y] in
theorem piece_norm (h : Local L) (U : Op (X × A)) (V : Op (Y × B)) :
    ‖piece U V (mat L)‖ ≤ ‖U‖+‖V‖+mass L := by
  unfold piece
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (embed_norm _ _) (embed_norm _ _)))
    ((embed_norm _ _).trans h.norm))


end JointAreaLaws.Step
