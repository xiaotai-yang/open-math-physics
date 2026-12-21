import ThermalSeparability.Signals.Center

/-! One pair of local devices suffices for both tasks. The first
conclusion uses a bound on the information outside the two middle
registers. The second uses real-time locality. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X] [DecidableEq Y]

variable {ρ : State X} {j : Op A →⋆ₐ[ℂ] Op X} {k : Op C →⋆ₐ[ℂ] Op X}
  {q H T : ℝ} {τ : State ((A × A) × C)}

def allowance (q H : ℝ) := H*q^4/2
def pptConstant := 1 + pptCost

namespace Device

variable (L : Device ρ j (allowance q H)) (R : Device ρ k (allowance q H))

def twice := lr L.near L.near
def source := lr L.actual L.actual

theorem cost_twice : Columns.size ρ (L.source - L.twice) ≤ H*q^4 :=
  (replace_lr L.localIso L.fixed).trans ((add_le_add L.error L.error).trans_eq
    (by unfold allowance;ring))

theorem price (hq : 0 < q) (hs : q ≤ 1) (hH : 1 ≤ H) :
    2*allowance q H ≤ H*q := by
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one hq.le hs (by decide : (4:ℕ)≠0))
    (zero_le_one.trans hH)]

theorem memory_error (hH : 1 ≤ H) :
    trNorm (ρ.mat-memory ρ (L.devices R)) ≤ 6*H*q^4 := by
  have g : memory ρ (lr L.source R.actual) = ρ.mat :=
    (L.fixed.lr L.fixed).lr R.fixed
  have v := (((L.iso.lr L.iso).lr R.iso).memory_near (L.devices_iso R) ρ)
  change trNorm (memory ρ (lr L.source R.actual) - _) ≤ _ at v
  rw [g] at v
  apply v.trans
  have x := (replace_lr (L:=L.source) (R':=R.near) (L.localIso.lr L.localIso) R.fixed).trans
    (add_le_add L.cost_twice R.error)
  change Columns.size ρ (lr L.source R.actual-L.devices R) ≤ H*q^4+_ at x
  change 2*Columns.size ρ (lr L.source R.actual-L.devices R) ≤ _
  unfold allowance at x
  apply (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [show 0 ≤ H*q^4 by positivity]

theorem ppt {D E F : Type} [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [Nonempty D] [Nonempty E] [Nonempty F] {e : (B × E) × (D × F) ≃ X}
    [Nonempty B] (l : LeftLocal e L.twice) (r : RightLocal e R.near)
    (hi : mutualInfo (ρ.relabel e) - mutualInfo (Recovery.middle (ρ.relabel e)) ≤ H)
    (hq : 0 < q) (hs : q ≤ 1) (hH : 1 ≤ H)
    (h : L.separate R) (comm : L.commuting k) (hτ : Reference ρ j k τ) :
    PPTApprox τ (pptConstant*H*q) := by
  have p := scaled_approx (L.localIso.lr L.localIso) R.localIso l r hi
    (L.memory_error R hH) hq hs hH
  have e := L.projects R h comm hτ
  apply ((p.crop _ _).near e).mono
  unfold pptConstant
  linarith only [price hq hs hH]

theorem signed [Nonempty A] [Nonempty C] (hp : ρ.Faithful)
    (hq : 0 < q) (hs : q ≤ 1) (hH : 1 ≤ H) (ht : 1 ≤ T) (he : exp (-T) ≤ q)
    (h : L.separate R) (comm : L.commuting k) (hτ : Reference ρ j k τ)
    (hu : ∀ t, |t| ≤ T+1 → Exchange ρ L.twice (forward ρ t R.actual) (H*q^4))
    (hm : ShortRotations ρ L.twice R.near q H) :
    SignedTests τ (29*H*q) := by
  have x : Tests ρ L.source L.twice R.actual R.near q H T :=
    ⟨hp,L.localIso.lr L.localIso,L.fixed.lr L.fixed,R.localIso,R.iso,R.fixed,
      L.cost_twice,R.error.trans (by unfold allowance;linarith [show 0 ≤ H*q^4 by positivity]),
      hu,hm,hH,ht,hq,hs,he⟩
  apply ((x.signed_tests.crop _ _).near (L.projects R h comm hτ)).mono
  linarith only [price hq hs hH]

end Device
end ThermalSeparability.Signals
