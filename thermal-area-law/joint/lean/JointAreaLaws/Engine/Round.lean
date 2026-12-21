import JointAreaLaws.Engine.Trace

/-! Rounding a computed table to the prescribed number of fractional bits. This supplies exactly the fixed-exponent input format of the certified scalar contraction. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Numeric
variable {I J : Type} {G : Shadow.Gauge I} {D : Context J} {f : J → I}
    {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X} {n : I → ℕ}
    {A : ∀ i,X i → ℂ} {M : ∀ i,Op (X i)}

def Resolved (G : Shadow.Gauge I) (n : I → ℕ)
    (A : ∀ i,X i → ℂ) (v : ∀ i,X i → Digit) :=
  ∃ k,∀ i,G.high k i → ∀ j,‖decoded (n i) (v i j)-A i j‖ ≤ 4/2^(n i)

theorem round_array (h : Values S A) (hn : Known G n) :
    ∃ v : ∀ i,X i → Digit, Calc G.C (fun i => table (S.e i) (v i)) ∧ Resolved G n A v := by
  obtain ⟨q,hq,he⟩ := h.compute
  obtain ⟨k,hk⟩ := he.precise (G := S.focus) (hn.small.reindex Sigma.fst)
  let v i j := encode (n i) (q i j)
  refine ⟨v,S.write (calc_encode (S.keep.lift hn.known) (S.keep.small hn.size) (S.read hq)),k,?_⟩
  intro i hi j
  have hu := hk ⟨i,j⟩ hi
  apply (norm_sub_le_norm_sub_add_norm_sub _ (value (q i j)) _).trans
  apply (add_le_add (Shadow.round _ _) hu).trans
  change 2*tiny (n i)+tiny (n i) ≤ 4/2^(n i)
  rw [div_eq_mul_inv,tiny];linarith [tiny_pos (n i),show (0:ℝ) < (2^(n i):ℝ)⁻¹ by positivity]

theorem fixed_decode {X : Type} (p : ℕ) (D : Matrix X X Digit) (x y : X) :
    (Fixed D p).value x y = decoded p (D x y) := by
  rw [Block.value,Matrix.smul_apply,smul_eq_mul,Block.mantissa,Matrix.of_apply,
    times_decode p,Fixed]
  simp only [_root_.zpow_neg,zpow_natCast,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
  exact inv_mul_cancel_left₀ (by positivity : (2:ℂ)^p ≠ 0) _

def Precise (G : Shadow.Gauge I) (n : I → ℕ) (M : ∀ i,Op (X i))
    (P : ∀ i,Block (X i)) :=
  ∃ k,∀ i,G.high k i → ∃ D : Matrix (X i) (X i) Digit,
    P i = Fixed D (n i) ∧ ∀ x y,‖((P i).value-M i) x y‖ ≤ 4/2^(n i)

theorem round_matrix (h : Grid S S M) (hn : Known G n) :
    ∃ P : ∀ i,Block (X i),Packed G.C S.e P ∧ Precise G n M P := by
  obtain ⟨v,hv,k,hk⟩ := round_array (S := S.prod S) (A := fun i x => M i x.1 x.2) h hn
  let R i := Matrix.of fun x y => v i (x,y)
  refine ⟨fun i => Fixed (R i) (n i),hn.known.ofNat.ineg.pair
    (S.width.matrix S.width S.e S.e R ?_),k,?_⟩
  · intro J D f x y he hx hy
    have hx' : (S.lift he).index x := hx
    have hy' : (S.lift he).index y := hy
    have hh : Calc D (fun j => table (((S.lift he).prod (S.lift he)).e j) (v (f j))) := he.lift hv
    exact ((S.lift he).prod (S.lift he)).access_key hh (hx'.pair hy')
  intro i hi
  refine ⟨R i,rfl,fun x y => ?_⟩
  rw [Matrix.sub_apply,fixed_decode]
  exact hk i hi (x,y)


end JointAreaLaws.Engine
