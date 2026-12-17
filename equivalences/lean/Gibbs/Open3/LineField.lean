import Gibbs.Open3.Assets

/-! # Reference, arbitrary complex side field, and the exact reversed side field -/
noncomputable section
open Finset Real Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
open Bath Slab
variable {d T n : ℕ} {Λ E C : Region d} {S U : Slab d}
  {α B M N Q : ℝ} {e : Economy d} {w : ℂ}

variable {c : Scales d} {P F X Y : Region d} {Z : Code Λ}
  {A I J G : Sensor Λ} {H : Bath Λ} {x : Site d}

namespace Slab
variable {r : ℕ} {A₀ A₁ A₂ A₃ : Sensor U.sites} {a₁ a₂ a₃ : ℂ}

open Open3.Tube
variable {M₀ M₁ : Sensor S.sites} {D : ℂ → ℂ → Sensor S.sites}
   {β : ℂ} {H₀ : Bath S.sites}

def reference (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d) : Bath S.sites :=
  ⟨S.checks S.edges,n,(S.checks S.edges).cells,P,S.price S.edges c,c.t,c.t,zeros S.sites⟩

def sidePrice (p : Site d → ℂ) (F : Region d) (β : ℂ) (x : Site d) :=
  p x * if x ∈ F then Complex.exp (2*β) else 1

def lineField (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d) (w β : ℂ) :
    Bath S.sites :=
  ⟨S.checks S.edges,n,(S.checks S.edges).cells \ S.side S.edges,P,
    sidePrice (S.price S.edges c) (S.side S.edges) β,c.t,fugacity c.α w,zeros S.sites⟩

def reverseField (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d) (w : ℂ) :=
  (drive (S.reference P n c) c.α w).adjust (S.sheet 1)

lemma sidePrice_eq {p : Site d → ℂ} (v : x ∉ F) : sidePrice p F β x = p x := by simp [sidePrice,v]

lemma sidePrice_bright (h : β.im = 0) {p : Site d → ℂ} (v : ∀ x, Bright (p x)) (F : Region d) (x : Site d) :
    Bright (sidePrice p F β x) := by
  apply (v x).mul
  split
  · have t : (β.re : ℂ) = β := Complex.ext rfl h.symm
    rw [← t,show (2:ℂ)*β.re = ((2*β.re:ℝ):ℂ) by push_cast; rfl,← Complex.ofReal_exp]
    exact Bright.real (exp_pos _).le
  exact Bright.one

lemma line_priced (a : ‖β‖ ≤ 3*c.e.K) :
    (S.lineField P n c w β).Priced (S.side S.edges) c.e.K (6*c.e.K) := by
  refine ⟨by linarith [c.e.Kpos],?_⟩
  intro x _
  simp only [lineField,sidePrice,norm_mul]
  refine (mul_le_mul_of_nonneg_right (S.price_le _ _ _) (norm_nonneg _)).trans ?_
  split
  · rw [Complex.norm_exp,← exp_add,exp_le_exp,Complex.mul_re]
    norm_num
    linarith [(Complex.re_le_norm β).trans a]
  simp

lemma line_real (m : Tested c M₀) (p : SignalReal M₀) (h : β.im = 0) :
    RealLaw (S.lineField P n c 0 β) M₀ :=
  m.real p rfl (fugacity_zero _) (sidePrice_bright h (S.price_real _ _) _)

structure MatrixTests (S : Slab d) (c : Scales d) (D : ℂ → ℂ → Sensor S.sites) : Prop where
  ready : ∀ w : ℂ, ‖w‖ < 1 → ∀ β : ℂ, ‖β‖ ≤ 3*c.e.K → Tested c (D w β)
  real : ∀ β : ℂ, ‖β‖ ≤ 3*c.e.K → β.im = 0 → SignalReal (D 0 β)
  regular : ∀ w : ℂ, ‖w‖ < 1 → ∀ W ⊆ S.sites, ∀ s, DifferentiableAt ℂ (fun u => D u 0 W s) w
  side : ∀ w : ℂ, ‖w‖ < 1 → ∀ β : ℂ, ‖β‖ ≤ 3*c.e.K →
    ∀ W ⊆ S.sites, Apart 50 (S.side S.edges) W → ∀ s, D w 0 W s = D w β W s

lemma zero_price (c : Scales d) : ‖(0 : ℂ)‖ ≤ 3*c.e.K := by rw [norm_zero];linarith [c.e.Kpos]
lemma K_price (c : Scales d) : ‖(c.e.K:ℂ)‖ ≤ 3*c.e.K := by
  rw [Complex.norm_of_nonneg (by linarith [c.e.Kpos])]
  linarith [c.e.Kpos]

lemma MatrixTests.base (h : MatrixTests S c D) (u : ‖w‖ < 1) :
    Tested c (D w 0) := h.ready w u _ (zero_price _)

lemma MatrixTests.edit (h : MatrixTests S c D) (u : ‖w‖ < 1) (k : ‖β‖ ≤ 3*c.e.K) :
    Edit (drive (S.reference P n c) c.α w) (S.lineField P n c w β)
      (D w 0) (D w β) (S.side S.edges) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ i => by simp [reference,lineField,drive,i],
    fun _ _ i => (sidePrice_eq i).symm,h.side w u β k⟩

lemma MatrixTests.reverse (h : MatrixTests S c D) (u : ‖w‖ < 1) :
    Edit (S.reverseField P n c w) (S.reverseField P n c w)
      (D w 0) (D w c.e.K) (S.side S.edges) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => rfl,h.side w u _ (K_price c)⟩

end Slab
end Gibbs.Open3
