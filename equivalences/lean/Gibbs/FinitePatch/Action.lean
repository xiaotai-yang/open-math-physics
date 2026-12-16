import Gibbs.FinitePatch.Lift

/-! # Exact action of the finite expansion on every input -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}


def correction (B : Bins r ε) (E : Aug H G) (t : ℝ) (x : Site d) (s : ℕ) : Aug H G :=
  E + (t:ℂ) • (E * lift H G (collected (rest B) H x s))

def start (w : Vacuum (plus G)) (Y : Op (Block H)) : Aug H G := Y ⊗ₖ (w.state H.sites).mat

def test (w : Vacuum (plus G)) (W : Op (Block H × G.V H.sites)) (x : Site d) : Aug H G :=
  Sandwich.test (Λ:=H.sites) w W x

variable {E : Aug H G} {η : ℝ}

lemma on_input (w : Vacuum (plus G)) (A Y : Op (Block H)) :
    lift H G A * start w Y = start w (A*Y) := by
  rw [lift,left_test,start,start,←mul_kronecker_mul,one_mul]

lemma moved (h : JumpPatch.Splits w H W x s p t η E) (Y : Op (Block H)) :
    test w W x * start w Y =
      (E + (t:ℂ) • (E * lift H G (JumpPatch.patch H x s))) * start w Y := by
  have h₀ : test w W x * start w Y =
      E * start w (((1 : Op (Block H)) + (t:ℂ) •
        (show Op (Block H) from JumpPatch.patch H x s))*Y) := h.action Y
  rw [h₀,←on_input,map_add,map_one,map_smul,←Matrix.mul_assoc,Matrix.mul_add,mul_one,Matrix.mul_smul]

lemma sum_eq (B : Bins r ε) (h : JumpPatch.Splits w H W x s p t η E) (Y : Op (Block H)) :
    test w W x * start w Y =
      (correction B E t x s + expansion B E t x s) * start w Y := by
  rw [moved h,correction,expand,exact_sum,map_sub,Matrix.mul_sub,smul_sub]
  rw [add_assoc, sub_add_cancel]

lemma no_error (B : Bins r ε) (h : JumpPatch.Splits w H W x s p t η E) :
    correction B E t x s * start w (reference H).mat = 0 := by
  have e : E * start w (reference H).mat = 0 := h.vacuum
  rw [correction, Matrix.add_mul,e,Matrix.smul_mul,Matrix.mul_assoc,on_input,clean]
  simp [start]

end Gibbs.FinitePatch
