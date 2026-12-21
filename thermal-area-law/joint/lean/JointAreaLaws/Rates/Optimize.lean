import JointAreaLaws.Rates.Contract

/-! The integer scores and a fixed sweep count suffice to calibrate an interval once its two children have been calibrated. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Conditioning Segment Field Numeric
namespace Plan
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {a : Plan} {M : Fin m → Row A (a.Inner A)} {b : ℝ}
    {H : Field.Line (Fin m) (a.Register A) (a.Register A) (a.Register A)}

def Query (a : Plan) (E : Finset (Fin m) → Energy (Fin m → a.Physical A))
    (s : Finset (Fin m)) (v : ℚ) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (B : Fin m → Op (a.Register A × a.Register A))
    (P : Fin m → a.Package A J) (j : J) (Q : Numeric.Block (Boundary.Double J)),
    a.Certificate (finRotate m) B P E (1/2) ∧ a.Measured B P j s Q ∧ v = Q.log a.size

theorem Query.error {E : Finset (Fin m) → Energy (Fin m → a.Physical A)}
    {s : Finset (Fin m)} {v : ℚ} (h : a.Query E s v) (hm : 0 < m) :
    |(v:ℝ)-log (Process.total a.weight E (Loop.upper s))| ≤ a.error := by
  obtain ⟨_,_,_,_,_,_,_,hc,hq,rfl⟩ := h
  exact hc.read hm (by simp) hq

abbrev Fields (a : Plan) (m : ℕ) (A : Type) := Fin m → a.Pair A
abbrev Axis (a : Plan) (A : Type) := Search.Axis (a.Register A) (a.Register A)
abbrev Index (a : Plan) (A : Type) := Search.Counts (a.Axis A)
abbrev Scores (a : Plan) (m : ℕ) (A : Type) :=
  a.Fields m A → Fin m → a.Index A → ℚ

def rawScores (a : Plan) (F : a.Scores m A) (U : a.Fields m A) (i : Fin m) (v : a.Index A) :=
  query ((2^a.base:ℚ)⁻¹) (F U i v) (taxApprox (a.Register A) a.pen a.size)

def ValidScores (a : Plan) (H : Field.Line (Fin m) (a.Register A) (a.Register A) (a.Register A))
    (q : Params (a.Register A) (a.Register A)) (F : a.Scores m A) :=
  ∀ U,Ready q.bound U → ∀ i v,(q.fields v).small (2*q.bound+1) →
    ∀ hu : Legal (Function.update U i (q.fields v)),a.Query (H.energy true hu) {i} (F U i v)

variable (o : a.Register A) (menu : List (a.Axis A))

theorem Alphabet.correct (ha : Alphabet A a) (hm : 0 < m)
    {q : Params (a.Register A) (a.Register A)} (hq : q.Valid) (he : q.mesh = a.mesh)
    {F : a.Scores m A} (hf : a.ValidScores H q F) : q.Correct H a.weight (a.rawScores F) := by
  intro P hp i
  have hv : q.mesh = (↑((2^a.base:ℚ)⁻¹):ℝ) := by rw [he,mesh,tiny];push_cast;rfl
  refine Numeric.correct hq hp.1 hv i (F P i) (offset := taxApprox (a.Register A) a.pen a.size)
    ?_ ?_
  · rw [he]
    exact (tax_error (a.Register A) a.pen a.size).trans ((a.offset ha).trans
      ((show a.margin ≤ a.error from exp_le_exp.mpr (by linarith [a.prec_min])).trans a.query_mesh))
  intro v hv'
  have ht := hf P hp i v hv' (update_legal hp.1 (q.fields_h v) i)
  exact (ht.error hm).trans (by rw [he];exact a.query_mesh)

def Calibrated (a : Plan) (H : Field.Line (Fin m) (a.Register A) (a.Register A) (a.Register A))
    (b : ℝ) (P : a.Fields m A) :=
  Ready (a.ball b) P ∧
  Flags.mass (Conditioning.weight H a.weight P) ≤ (1+a.tolerance)*Conditioning.weight H a.weight P ∅

def tune (a : Plan) (b : ℝ) (o : a.Register A) (menu : List (a.Axis A)) (l : List (Fin m))
    (F : a.Scores m A) (P : a.Fields m A) :=
  (a.settings b o menu).improve (a.rawScores F) l a.scans P

theorem optimize (ha : Alphabet A a) (hm : 0 < m) (hb : 0 ≤ b) (hb' : b ≤ (a.u:ℝ)^2)
    (h : Grouped M (finRotate m) (a.link b)) (hmn : ∀ i,i ∈ menu)
    (l : List (Fin m)) (hl : ∀ i,i ∈ l) (hs : (l.length:ℝ) ≤ exp a.prec)
    {F : a.Scores m A} (hf : a.ValidScores h.line (a.settings b o menu) F)
    {P : a.Fields m A} (hp : Ready (a.ball b) P)
    (hP : Flags.mass (Conditioning.weight h.line a.weight P) ≤
      exp (2*a.link b+2) * Conditioning.weight h.line a.weight P ∅) :
    a.Calibrated h.line b (a.tune b o menu l F P) := by
  have hq := ha.valid hb hb' o hmn
  exact h.finish a.weight_pos (by have := a.wide;omega) a.ku hq (ha.radius hb)
    (ha.correct hm hq rfl hf) hp hl (exp_pos _) (a.tolerance_small.trans (by norm_num))
    (ha.penalty hb' hs) hP (a.scans_enough hb')

theorem calibrated_logZ (hm : 0 < m) {P : a.Fields m A} (hc : a.Calibrated H b P)
    {E : Energy (Fin m → a.Physical A)} (he : E.mat = H.base)
    {z : ℚ} (hz : a.Query (H.energy true hc.1.1) ∅ z) :
    |(z:ℝ)-log E.Z| ≤ exp (-((a.p:ℝ)+1)) :=
  (logZ_estimate he hc.1.1 hc.2 (exp_pos _).le (hz.error hm)).trans a.total_accuracy

end Plan


end JointAreaLaws.Rates
