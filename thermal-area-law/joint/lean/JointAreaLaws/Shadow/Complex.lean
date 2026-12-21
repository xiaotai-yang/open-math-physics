import JointAreaLaws.Shadow.Sqrt

/-! Complex arithmetic from two dyadic approximations. Both coordinates share the working precision. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open scoped ComplexConjugate
variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I} {x : I → ℝ}
    {z u v : I → ℂ} {a b : I → ℚ} {n : I → ℕ}

structure Near (G : Gauge I) (z : I → ℂ) : Prop where
  re : Acc G fun i => (z i).re
  im : Acc G fun i => (z i).im

theorem norm_entry (z : ℂ) : ‖z‖ ≤ |z.re|+|z.im| := Complex.norm_le_abs_re_add_abs_im z

namespace Near

theorem bound (h : Near G z) : Moderate G.w fun i => ‖z i‖ :=
  (h.re.bound.add h.im.bound).mono fun _ => norm_entry _

theorem compute (h : Near G z) :
    ∃ y : I → Gaussian, Calc G.C y ∧ Loss G.w G.p (fun i => ‖value (y i)-z i‖) := by
  obtain ⟨a,ha,he⟩ := h.re.compute
  obtain ⟨b,hb,hf⟩ := h.im.compute
  refine ⟨_,ha.pair hb,(he.add hf).mono fun i => (norm_entry _).trans ?_⟩
  simp [value]

theorem of_compute {v : I → Gaussian} (h : Calc G.C v)
    (hb : Moderate G.w (fun i => ‖z i‖))
    (he : Loss G.w G.p (fun i => ‖value (v i)-z i‖)) : Near G z := by
  refine ⟨⟨hb.mono (fun _ => Complex.abs_re_le_norm _),_,h.fst,he.mono fun i => ?_⟩,
    ⟨hb.mono (fun _ => Complex.abs_im_le_norm _),_,h.snd,he.mono fun i => ?_⟩⟩
  · simpa [value] using Complex.abs_re_le_norm (value (v i)-z i)
  simpa [value] using Complex.abs_im_le_norm (value (v i)-z i)

theorem lift (h : Near G z) (he : Extension G.C D f) : Near (G.lift he) fun j => z (f j) :=
  ⟨h.re.lift he,h.im.lift he⟩
theorem pull (h : Near G z) (f : J → I) : Near (G.pull f) fun j => z (f j) :=
  h.lift (Extension.pull G.C f)
theorem cut (h : Near G z) (b : I → Prop) : Near (G.cut b) (fun j => z j.val) := h.pull _
theorem lower (h : Near G z) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Near (G.atBits hc (G.digits.mono hn)) z :=
  ⟨h.re.lower hc hn,h.im.lower hc hn⟩
theorem congr (h : Near G z) (e : ∀ i,z i = u i) : Near G u := by rwa [← funext e]

theorem of_high {k : ℕ} (hb : Moderate G.w fun i => ‖z i‖)
    (h : Near (G.above k) (fun i => z i.val)) : Near G z :=
  ⟨Acc.of_high (k := k) (hb.mono fun _ => Complex.abs_re_le_norm _) h.re,
   Acc.of_high (k := k) (hb.mono fun _ => Complex.abs_im_le_norm _) h.im⟩

theorem cases {b : I → Bool} (h : Calc G.C b)
    (ht : Near (G.cut (fun i => b i = true)) (fun j => z j.val))
    (hf : Near (G.cut (fun i => b i ≠ true)) (fun j => z j.val)) : Near G z :=
  ⟨Acc.cases h ht.re hf.re,Acc.cases h ht.im hf.im⟩

theorem ite {b : I → Bool} (h : Calc G.C b) (ht : Near G z) (hf : Near G u) :
    Near G fun i => if b i then z i else u i :=
  cases h ((ht.cut _).congr fun j => by rw [if_pos j.property])
    ((hf.cut _).congr fun j => by rw [if_neg j.property])

theorem ofReal (h : Acc G x) : Near G fun i => x i := ⟨h,Acc.zero G⟩
theorem rat (G : Gauge I) (q : ℚ) : Near G fun _ => q :=
  (ofReal (Acc.const G q)).congr fun _ => by simp
theorem zero (G : Gauge I) : Near G (fun _ => 0) := ⟨Acc.zero _,Acc.zero _⟩
theorem one (G : Gauge I) : Near G (fun _ => 1) := ⟨Acc.one _,Acc.zero _⟩
theorem imaginary (G : Gauge I) : Near G (fun _ => Complex.I) := ⟨Acc.zero _,Acc.one _⟩
theorem nat (h : Calc G.C n) (hs : Small G.w n) : Near G fun i => n i :=
  (ofReal (Acc.nat h hs)).congr fun _ => by simp

theorem add (h : Near G z) (g : Near G u) : Near G fun i => z i + u i :=
  ⟨h.re.add g.re,h.im.add g.im⟩
theorem sub (h : Near G z) (g : Near G u) : Near G fun i => z i - u i :=
  ⟨h.re.sub g.re,h.im.sub g.im⟩
theorem neg (h : Near G z) : Near G fun i => -z i :=
  ⟨h.re.neg,h.im.neg⟩
theorem star (h : Near G z) : Near G fun i => Star.star (z i) :=
  ⟨h.re,h.im.neg⟩
theorem mul (h : Near G z) (g : Near G u) : Near G fun i => z i * u i :=
  ⟨(h.re.mul g.re).sub (h.im.mul g.im),(h.re.mul g.im).add (h.im.mul g.re)⟩
theorem sq (h : Near G z) : Acc G fun i => ‖z i‖^2 :=
  ((h.re.mul h.re).add (h.im.mul h.im)).congr fun _ => by rw [Complex.sq_norm];rfl

theorem inv (h : Near G z) (hz : ∀ i,z i ≠ 0) (hm : Moderate G.w (fun i => ‖(z i)⁻¹‖)) :
    Near G fun i => (z i)⁻¹ := by
  have ht : Moderate G.w (fun i => |(‖z i‖^2)⁻¹|) :=
    (hm.pow (fun _ => norm_nonneg _) (Small.const _ 2)).mono fun i => by
      simp [inv_pow,abs_of_nonneg]
  have he := h.sq.inv (fun i => by have := hz i;positivity) ht
  constructor
  · exact (h.re.mul he).congr fun i => by rw [Complex.inv_re,div_eq_mul_inv,Complex.sq_norm]
  exact (h.im.neg.mul he).congr fun i => by rw [Complex.inv_im,div_eq_mul_inv,Complex.sq_norm]

theorem div (h : Near G z) (g : Near G u) (hu : ∀ i,u i ≠ 0)
    (hm : Moderate G.w (fun i => ‖(u i)⁻¹‖)) : Near G fun i => z i / u i :=
  (h.mul (g.inv hu hm)).congr fun _ => (div_eq_mul_inv ..).symm

end Near


end JointAreaLaws.Shadow
