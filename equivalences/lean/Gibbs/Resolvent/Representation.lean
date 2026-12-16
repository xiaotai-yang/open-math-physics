import Gibbs.Resolvent.Patch
import Gibbs.Direct.Data
import Gibbs.Direct.Reference

/-! # The filtered parent gives an exact splitting with a local remainder -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}
variable {d n s r R : ℕ} {Λ I S : Region d} {B G : Layout d} {U V : Op (B.V Λ)}
  {i : I ⊆ Λ} {H : Sample d} {z : Site d} {C J e : ℝ}
open Double CompactChange Rotation
variable {F : Family d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {A : Op (Block H)} {C₀ : ℝ}


open Recovery Remote

lemma unaltered (H : Sample d) (z : Site d) (s : ℕ) :
    energy H z s * (reference H).mat = 0 := by
  exact kills (Parent.region_psd _ _) (pure_purification H.target)
    ((Parent.region_mean H.energy _ (vector_doubled H.target (Parent.idOp _))).trans
      (patch_vanish H _))

lemma local_low (h : Parent.Localized H (boxAt H.sites z s) C₀ e)
    (g : 0 < C₀) (v : 0 < e) (y : 7*s ≤ r) (p : 0 ≤ t) :
    ∃ W : Op (Block H), Local (Layout.data d)
      (hood_sub : each H.sites (2*r) z ⊆ H.sites) W ∧ ‖W‖ ≤ 1 ∧
      ‖W-low (energy H z s) t‖ ≤ t*(2*((countAt d s*C₀)*exp (-e*(r:ℝ)))) := by
  obtain ⟨W,l,n,_⟩ := local_box h g v y
  exact nearby (B:=Layout.data d) (i:=(hood_sub : each H.sites (2*r) z ⊆ H.sites))
    (U:=energy H z s) (Parent.region_psd H.energy (boxAt H.sites z s)) ⟨W,l,n⟩ p

lemma decompose (k : K.PosSemidef) (p : 0 ≤ t) (X : Op μ) :
    X = X * low K t + (t:ℂ) • ((X * low K t) * K) := by
  rw [Matrix.mul_assoc,←Matrix.mul_smul,←Matrix.mul_add,filter_eq k p,mul_one]

end Gibbs.Resolvent
