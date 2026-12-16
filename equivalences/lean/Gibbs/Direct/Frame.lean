import Gibbs.Direct.Slice

/-! # The prepared product and its one-site tests -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
open Remote
variable {τ : State κ} {X Y : Op (μ × κ)} {η : State (G.V Λ)}
  {P₀ Q₀ : Op (D.V Λ × G.V Λ)}
variable {w : Vacuum (D.pair G)} {C : ℝ} {z : Site d}

def profile (d : ℕ) (C c : ℝ) (r : ℕ) := C * exp (-c*(r:ℝ)^Iteration.power d)

structure Frame (v : Vacuum (D.pair G)) (U : Op (D.V Λ × G.V Λ))
    (ρ : State (D.V Λ)) (τ : State (G.V Λ)) (C c : ℝ) : Prop where
  unit : U ∈ unitary _
  out : act U (v.state Λ).mat = ρ.mat ⊗ₖ τ.mat
  aux : Alignment.Pure τ
  quasi : Refinement.QuasiLocal (D.pair G) (Λ := Λ) U C c
  coeff : 0 < C

lemma one_site (z : Site d) : Small ({z} : Region d) 0 := by
  intro y hy a ha
  rw [mem_singleton.mp hy,mem_singleton.mp ha]
  exact near_self _ _

lemma act_project (h : U ∈ unitary _) (p : Projection A) :
    Projection (act U A) := by
  have a := back_proj (show Uᴴ ∈ unitary _ from Unitary.star_mem h) p
  unfold back at a
  rwa [conjTranspose_conjTranspose] at a

def Readout (v : Vacuum (D.pair G)) (U : Op (D.V Λ × G.V Λ))
    (τ : State (G.V Λ)) (z : Site d) (A : Op (D.V Λ)) :=
  Patch.Slice τ (act U (miss v Λ {z})) A

lemma Frame.read (h : Frame w P₀ ω η C c) (a : Readout w P₀ η z L) :
    L.PosSemidef ∧ ‖L‖ ≤ 1 := by
  have p := act_project h.unit (miss_proj w Λ {z})
  exact ⟨slice_positive a p.pos,(Patch.Slice.bound a p.pos.isHermitian).trans p.bound⟩

end Direct
end Gibbs
