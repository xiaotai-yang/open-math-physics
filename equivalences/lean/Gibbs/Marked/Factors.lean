import Gibbs.Marked.Boxes

/-! # Supported and multiplicative relative Gibbs operators -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

lemma unit_local (a : Supported X A) (t : ℝ) : Supported X (time t A) := (a.scale t).exp

lemma rel_local (a : Supported X A) (b : Supported X B) : Supported X (relative A B) := by
  have h := unit_local a (1/2)
  rw [relative,time_neg]
  exact (h.mul (unit_local (a.add b) _)).mul h

lemma Boxes.locality (g : Boxes Λ V k b box) (a : Base Λ D k J) (U : Region d) :
    Supported U (function Λ D V box U) := by
  rw [g.local_change a]
  exact rel_local (core_local _ _ _) (batch_local active_sub (fun _ i => g.contain i) _)

lemma Boxes.factors (g : Boxes Λ V k b box) (a : Base Λ D k J) :
    Factors (space d k) Λ (function Λ D V box) := by
  intro X u Y v h
  have i (Z) : Supported Z (applied Λ V box Z) :=
    batch_local active_sub (fun _ i => g.contain i) _
  have j : applied Λ V box (X ∪ Y) = applied Λ V box X + applied Λ V box Y :=
    batch_split (fun _ n => cube_linked (g.cube _ n) a.pos) h _ _
  have e := core_local Λ D X
  have f := core_local Λ D Y
  rw [g.local_change a,g.local_change a,g.local_change a,a.split h,j]
  exact pair (e.apart f u v h.disjoint) (e.apart (i Y) u v h.disjoint)
    ((i X).apart f u v h.disjoint) ((i X).apart (i Y) u v h.disjoint)

lemma Boxes.empty (g : Boxes Λ V k b box) (D : Interaction d) :
    function Λ D V box ∅ = 1 := by
  rw [function,applied,batch_empty _ V active_sub (fun _ i => g.contain i),rel_nil]

lemma Boxes.full (g : Boxes Λ V k b box) (D : Interaction d) :
    function Λ D V box Λ = relative (total Λ D) (total Λ V) := by
  rw [function,applied,batch_full g.inside]

lemma hermitian (a : Base Λ D k J) (h : HermitianOn Λ V)
    (box : Region d → Region d) (U : Region d) : (function Λ D V box U).IsHermitian :=
  rel_herm a.herm.total (batch_herm active_sub h _ _)


end Gibbs.Marked
