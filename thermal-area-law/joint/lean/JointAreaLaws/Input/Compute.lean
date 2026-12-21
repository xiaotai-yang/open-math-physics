import JointAreaLaws.Input.Coefficient

/-! Actually computing the table coefficients, the number of preceding sites and the local basis digits on the binary machine. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Format A] {C : Context I}
    {n p x : I → ℕ} {F : I → List A} {T : I → Table}
    {L : I → List ℕ} {d k : ℕ} {u : I → Pairing d k} {v : I → ℚ}

theorem at_default (h : Calc C F) (hn : Calc C n) (a : A) :
    Calc C fun i => ((F i)[n i]?).getD a := by
  exact ((h.drop hn).headD a).congr fun i => by rw [← List.head?_drop];cases (F i).drop (n i) <;> rfl

theorem before (h : Calc C L) (hx : Calc C x) :
    Calc C fun i => prior (L i) (x i) :=
  (h.filter (p := fun i j => decide (j < x i)) fun _ _ _ _ he hy _ =>
    hy.lt (he.lift hx)).length

theorem axis_code (d : ℕ) (hx : Calc C x) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => axis d (x i) (n i) :=
  (hx.div ((Calc.const _ d).pow hn hs)).mod (Calc.const _ d)

theorem read_code (d : ℕ) (h : Calc C T) (hp : Calc C p) (hs : Small C.r p)
    (hn : Calc C n) (hx : Calc C x) :
    Calc C fun i => (T i).read d (p i) (n i) (x i) := by
  have hw := (Calc.const C d).pow h.fst.length h.size.fst.magnitudes
  exact Shadow.calc_read hp hs (at_default h.snd ((hn.mul hw).add hx) 0)

theorem padded_code (h : Calc C T) (h₁ : Calc C fun i => (u i).1.val)
    (h₂ : Calc C fun i => (u i).2.val) (H : I → ℕ → ℕ → Gaussian)
    (hf : Calc C (fun i => H i (u i).1.val (u i).2.val)) :
    Calc C fun i => pad d (T i).1.length (H i) (u i) := by
  have hw := (Calc.const C d).pow h.fst.length h.size.fst.magnitudes
  exact (((h₁.lt hw).and (h₂.lt hw)).ite hf (Calc.const _ 0)).congr
    fun _ => by simp [pad,valid]

theorem energy_code (h : Calc C T) (hp : Calc C p) (hs : Small C.r p)
    (hb : Calc C v) (h₁ : Calc C fun i => (u i).1.val)
    (h₂ : Calc C fun i => (u i).2.val) :
    Calc C fun i => (T i).energy d (p i) (v i) (u i) := by
  have ht := read_code d h hp hs h₁ h₂
  have hu := read_code d h hp hs h₂ h₁
  exact hb.greal.gtimes (padded_code h h₁ h₂
    (fun i => symmetric ((T i).read d (p i))) ((Calc.const _ (Gaussian.real (1/2))).gtimes
      (ht.gadd hu.gconj)))

theorem probe_code (h : Calc C T) (hp : Calc C p) (hs : Small C.r p)
    (h₁ : Calc C fun i => (u i).1.val) (h₂ : Calc C fun i => (u i).2.val) :
    Calc C fun i => (T i).probe d (p i) (u i) := by
  have ht := read_code d h hp hs h₁ h₂
  have hw : Calc C (fun i => shrink d k (p i)) :=
    (Calc.const _ 1).qdiv ((Calc.const _ 1).qadd ((Calc.const _ ((d:ℚ)^k)).qmul
      ((Calc.const _ 2).qdiv ((Calc.const _ 2).qpow hp hs))))
  exact padded_code h h₁ h₂ (fun i => attenuate d k (p i) ((T i).read d (p i))) (hw.greal.gtimes ht)


end JointAreaLaws.Input
