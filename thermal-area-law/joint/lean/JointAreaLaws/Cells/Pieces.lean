import JointAreaLaws.Cells.Couple
import JointAreaLaws.Links.Incidence

/-! A fixed number of binary-control interactions suffices for every
two-site term on the virtual grid, regardless of the particular local
dimensions. Zero coefficients are permitted. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 700000

variable {D d : ℕ} {Λ : Box D d} {X : Type} [Fintype X] [DecidableEq X]
  (e : X ≃ Λ.Config) (a b : Λ.Point)

def width (d : ℕ) := d*d*(d*d*(4*4))
abbrev Piece (d : ℕ) := Fin (width d)

def EndsAt (F : Ends X) := Acts e {a} F.A.op ∧ Acts e {b} F.B.op

variable {e a b} {F G : Ends X} {u v : Λ.Point} {M : Op X}

theorem EndsAt.clear (h : EndsAt e a b F) {A : Λ.Region} (hM : Acts e A M)
    (ha : a ∉ A) (hb : b ∉ A) : F.Clear M :=
  ⟨hM.comm h.1 (disjoint_singleton_right.mpr ha),hM.comm h.2 (disjoint_singleton_right.mpr hb)⟩

theorem EndsAt.remote (h : EndsAt e a b F) (k : EndsAt e u v G)
    (hd : Disjoint ({a,b}:Λ.Region) {u,v}) : F.Remote G := by
  rw [disjoint_left] at hd
  have h1 : a ∉ ({u,v} : Λ.Region) := hd (by simp)
  have h2 : b ∉ ({u,v} : Λ.Region) := hd (by simp)
  simp at h1 h2
  exact ⟨h.clear k.1 (by simpa using h1.1) (by simpa using h2.1),
    h.clear k.2 (by simpa using h1.2) (by simpa using h2.2)⟩

variable (e a b)
abbrev Labels (a b : Λ.Point) := Channel (Λ.Basis {a}) (Λ.Basis {b})

theorem labels_card : Fintype.card (Labels a b) ≤ width d := by
  have ha : Fintype.card (Λ.Basis {a}) ≤ d := by simpa using Λ.basis_card {a}
  have hb : Fintype.card (Λ.Basis {b}) ≤ d := by simpa using Λ.basis_card {b}
  simp only [Labels,Channel,Phase,Fintype.card_prod,Fintype.card_bool,width]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul (Nat.mul_le_mul ha hb) le_rfl)

variable {a b}
def split (h : a ≠ b) :=
  couple e (disjoint_singleton.mpr h)

def terminals (h : a ≠ b) (p : Labels a b) :=
  (controls p).lift (split e h)

theorem ends_place (h : a ≠ b) (p : Labels a b) : EndsAt e a b (terminals e h p) := by
  constructor
  · change Acts _ _ (couple _ _ (leftOp _ _ (mirror _ _ _).op))
    rw [couple_left];exact here_acts _ _ _
  change Acts _ _ (couple _ _ (rightOp _ _ (mirror _ _ _).op))
  rw [couple_right];exact here_acts _ _ _

theorem terminals_sum (h : a ≠ b) (L : Op (Λ.Basis {a} × Λ.Basis {b})) (hs : L.IsHermitian) :
    ∑ p,(terminals e h p).target (scalar L p).re = split e h L := by
  simp only [terminals,Ends.target_lift,← map_sum,expand L hs]

structure Pieces (a b : Λ.Point) (M : Op X) where
  F : Piece d → Ends X
  w : Piece d → ℝ
  loc : ∀ p,EndsAt e a b (F p)
  bound : ∀ p, |w p| ≤ ‖M‖
  total : ∑ p,(F p).target (w p) = M

theorem exists_pieces (h : a ≠ b) (hm : M.IsHermitian) (ha : Acts e {a,b} M) :
    Nonempty (Pieces e a b M) := by
  classical
  have hA : Acts e ({a} ∪ {b}) M := by simpa using ha
  obtain ⟨L,hl,hs⟩ := couple_onto e (disjoint_singleton.mpr h) hA hm
  let f : Labels a b ↪ Piece d := (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin];exact labels_card _ _)).some
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun f.injective
  let w (i : Piece d) := if i ∈ Set.range f then (scalar L (g i)).re else 0
  refine ⟨fun i => terminals e h (g i),w,fun _ => ends_place _ _ _,?_,?_⟩
  · intro i
    unfold w;split
    · exact (scalar_norm _ _).trans_eq ((couple_norm e _ L).symm.trans (congrArg norm hl))
    rw [abs_zero];exact norm_nonneg _
  rw [← show split e h L = M from hl,← terminals_sum e h L hs]
  symm
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro i hi
    unfold w;rw [if_neg hi,Ends.target,Complex.ofReal_zero,zero_smul]
  intro p
  simp only [w,Set.mem_range_self,if_true,hg p]

end JointAreaLaws.Cells
