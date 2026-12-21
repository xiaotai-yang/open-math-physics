import JointAreaLaws.Shadow.Shape

/-! Uniform access to approximate arrays and stable finite sums. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {S : Shape G X} {T : Shape G Y} {a b : ∀ i,X i → ℂ}

def Values (S : Shape G X) (a : ∀ i,X i → ℂ) :=
  Near S.focus (fun j => a j.1 j.2)

theorem Acc.sum (S : Shape G X) (a : ∀ i,X i → ℝ)
    (h : Acc S.focus (fun j => a j.1 j.2)) : Acc G fun i => ∑ j,a i j := by
  obtain ⟨v,hv,he⟩ := h.compute
  let y (i : I) (j : X i) := v ⟨i,j⟩
  have hb : Moderate G.w (fun i => ∑ j,|a i j|) :=
    Moderate.sum (F := fun i j => |a i j|) S.small h.bound
  have hh : Loss G.w G.p (fun i => ∑ j,|(y i j:ℝ)-a i j|) :=
    Loss.sum (F := fun i j => |(y i j:ℝ)-a i j|) S.small he
  refine ⟨hb.mono (fun _ => abs_sum_le_sum_abs _ _),_,S.width.sum S.e y (S.access hv),hh.mono ?_⟩
  intro i
  simp only [Rat.cast_sum,← Finset.sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem Shape.point (S : Shape G X) : (S.lift S.keep).index Sigma.snd := S.key

theorem Shape.access_key (S : Shape G X) {A : Type} [Format A] {F : ∀ i,X i → A}
    (h : Calc G.C fun i => table (S.e i) (F i)) {x : ∀ i,X i} (hx : S.index x) :
    Calc G.C fun i => F i (x i) := h.access _ _ id x (Extension.pull G.C id) hx

namespace Values
theorem intro (S : Shape G X) (a : ∀ i,X i → ℂ)
    (h : ∀ (J : Type) (D : Context J) (f : J → I) (x : ∀ j,X (f j)),
      ∀ he : Extension G.C D f,(S.lift he).index x →
      Near (G.lift he) (fun j => a (f j) (x j))) : Values S a :=
  h _ _ _ Sigma.snd S.keep S.point

theorem visit (h : Values S a) (he : Extension G.C D f) {x : ∀ j,X (f j)}
    (hx : (S.lift he).index x) :
    Near (G.lift he) fun j => a (f j) (x j) :=
  Near.lift h (S.focus_lift he hx)

theorem get (h : Values S a) {x : ∀ i,X i} (hx : S.index x) :
    Near G fun i => a i (x i) := h.visit (Extension.pull G.C id) hx

theorem lift (h : Values S a) (he : Extension G.C D f) :
    Values (S.lift he) (fun j => a (f j)) := by
  apply intro
  exact fun _ _ _ _ hu hx => h.visit (he.trans hu) hx

theorem pull (h : Values S a) (f : J → I) : Values (S.pull f) (fun j => a (f j)) :=
  h.lift (Extension.pull G.C f)

theorem congr (h : Values S a) (e : ∀ i j,a i j = b i j) : Values S b :=
  Near.congr h fun _ => e _ _

theorem sum (h : Values S a) : Near G fun i => ∑ j,a i j :=
  ⟨(Acc.sum S (fun i j => (a i j).re) (Near.re h)).congr fun _ => (Complex.re_sum ..).symm,
   (Acc.sum S (fun i j => (a i j).im) (Near.im h)).congr fun _ => (Complex.im_sum ..).symm⟩

theorem bound (h : Values S a) :
    Moderate (fun j : Sigma X => G.w j.1) (fun j => ‖a j.1 j.2‖) := Near.bound h

theorem compute (h : Values S a) :
    ∃ v : ∀ i,X i → Gaussian, Calc G.C (fun i => table (S.e i) (v i)) ∧
      Loss (fun j : Sigma X => G.w j.1) (fun j => G.p j.1)
        (fun j => ‖value (v j.1 j.2)-a j.1 j.2‖) := by
  obtain ⟨v,hv,he⟩ := Near.compute h
  exact ⟨fun i x => v ⟨i,x⟩,S.write hv,he⟩

theorem of_compute {v : ∀ i,X i → Gaussian} (h : Calc G.C (fun i => table (S.e i) (v i)))
    (hb : Moderate (fun j : Sigma X => G.w j.1) (fun j => ‖a j.1 j.2‖))
    (he : Loss (fun j : Sigma X => G.w j.1) (fun j => G.p j.1)
        (fun j => ‖value (v j.1 j.2)-a j.1 j.2‖)) : Values S a :=
  Near.of_compute (S.read h) hb he

end Values

theorem Near.sum (S : Shape G X) (a : ∀ i,X i → ℂ)
    (h : ∀ (J : Type) (D : Context J) (f : J → I) (x : ∀ j,X (f j)),
      ∀ he : Extension G.C D f,(S.lift he).index x →
      Near (G.lift he) (fun j => a (f j) (x j))) :
    Near G fun i => ∑ j,a i j := (Values.intro S a h).sum

theorem Near.sumRange {n : I → ℕ} (h : Calc G.C n) (hs : Small G.w n) (F : I → ℕ → ℂ)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      ∀ he : Extension G.C D f, Calc D (fun j => (k j).val) →
      Near (G.lift he) (fun j => F (f j) (k j))) :
    Near G fun i => ∑ j ∈ range (n i),F i j :=
  (Near.sum (Shape.interval (G := G) h hs) (fun i j => F i j) hf).congr
    fun i => Fin.sum_univ_eq_sum_range (F i) (n i)


end JointAreaLaws.Shadow
