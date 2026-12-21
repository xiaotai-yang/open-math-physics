import JointAreaLaws.Conditioning.Values

/-! A conditional score can be obtained by taking the logarithm of the marked transfer calculation and rounding on the search mesh. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch
variable {I X Y Z A : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {P : I → Field.Pair Y Z} {b w h e : ℝ} {i : I} {H : Line I X Y Z}

def Ready (b : ℝ) (P : I → Field.Pair Y Z) := Legal P ∧ Field.Bounded P (2*b)

structure Params (Y Z : Type) where
  y : Y
  z : Z
  axes : List (Axis Y Z)
  bound : ℝ
  mesh : ℝ
  steps : ℕ

namespace Params
variable (p : Params Y Z)
abbrev Index (Y Z : Type) := Counts (Axis Y Z)

def fields (v : Index Y Z) : Field.Pair Y Z :=
  ⟨windowL p.y p.mesh v,windowR p.z p.mesh v⟩

theorem fields_h (v : Index Y Z) : (p.fields v).herm :=
  ⟨(basic _).hermitian _ _,(basic _).hermitian _ _⟩

def queries (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z) (i : I)
    (s : Index Y Z → ℤ) :=
  ∀ v,(p.fields v).small (2*p.bound+1) →
    |log (no H w (Function.update P i (p.fields v)) i) - log (tax X w) - p.mesh^2*s v| ≤ p.mesh^2

def quantize (p : Params Y Z) (a : ℝ) : ℤ := ⌊a / p.mesh^2 + 1/2⌋

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem nearest (hh : 0 < p.mesh) (a : ℝ) :
    |a - p.mesh^2*p.quantize a| ≤ p.mesh^2 / 2 := by
  have he := Int.floor_le (a / p.mesh^2 + 1/2)
  have hu := Int.lt_floor_add_one (a / p.mesh^2 + 1/2)
  have ht : 0 < p.mesh^2 := by positivity
  rw [quantize,abs_le]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left he ht.le
    rw [mul_add,mul_div_cancel₀ _ ht.ne'] at h₁;linarith
  have h₂ := mul_lt_mul_of_pos_left hu ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',mul_add] at h₂;linarith

variable {p}

omit [Nonempty A] in
theorem near_score {O : Op (A × Y × Z)} (hv : View H w P i O) (hw : 0 < w)
    {s : Index Y Z → ℤ} (hs : p.queries H w P i s) :
    NearScore O (H.site i) p.y p.z p.mesh (2*p.bound+1) s := by
  intro v hu hz
  have he := hs v ⟨hu,hz⟩
  rw [hv.log hw (p.fields_h v)] at he
  exact he

omit [Nonempty X] in
theorem queries_of_numeric (hh : 0 < p.mesh)
    (g : Index Y Z → ℝ) (hg : ∀ v,(p.fields v).small (2*p.bound+1) →
      |log (no H w (Function.update P i (p.fields v)) i) - log (tax X w) - g v| ≤ p.mesh^2/2) :
    p.queries H w P i (fun v => p.quantize (g v)) := by
  intro v hv
  exact (abs_sub_le _ (g v) _).trans ((add_le_add (hg v hv)
    (p.nearest hh (g v))).trans_eq (by ring))

end Params

open Channel Process

variable {n d : ℕ} {J : Type} [Fintype J] [DecidableEq J] [NeZero d]
    {Q : I → Data d J X Y Z} {z : ℂ} {x η a ε : ℝ}

theorem query_estimate (hp : Legal P) (hw : 0 < w) (ha : 0 ≤ a)
    (hc : Process.Circuit (buffer X (pairGates H.p (Step.euler (H.shifted true P) z)))
      (H.tag true hp) (H.energy true hp) z (Kernel.ticks n) x η)
    (ht : Kernel.ticks n*z.re = 1/2)
    (he : overhead (Fintype.card I) a (Kernel.ticks n*η) w ≤ ε) (he' : ε ≤ 1/6)
    (hv : ∀ i,Realized n (Q i) (H.tag true hp i) z a) (j : J) (i : I) :
    let t := score n H.p (Step.euler (H.shifted true P) z) Q j w (Flags.marked i)
    0 < t ∧ |log t-log (no H w P i)| ≤ 6*ε := by
  rw [no,weight_eq H w hp]
  exact log_score hc ht hw ha he he' hv j (marked_up i) (marked_nonempty i)


end JointAreaLaws.Conditioning
