import Gibbs.Direct.Tail

/-! # Concentric supports for the two truncations -/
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

def boxAt (Λ : Region d) (z : Site d) (s : ℕ) :=
  hood Λ (each Λ s z) (6*s)

def countAt (d s : ℕ) := s+(2*(7*s)+1)^d

lemma box_sub (Λ : Region d) (z : Site d) (s : ℕ) :
    boxAt Λ z s ⊆ each Λ (7*s) z :=
  double_hood (by omega)

lemma each_nonempty (j : z ∈ Λ) (s : ℕ) : (each Λ s z).Nonempty :=
  ⟨z,in_each.mpr ⟨j,near_self _ _⟩⟩

lemma box_card (Λ : Region d) (z : Site d) (s : ℕ) :
    (boxAt Λ z s).card ≤ countAt d s := by
  apply (card_le_card (box_sub Λ z s)).trans
  apply le_add_left
  have b := each_vol Λ (7*s) z
  unfold vol at b
  rw [add_comm] at b
  exact_mod_cast b

lemma box_near (p : 7*s ≤ r) (Λ : Region d) (z : Site d) :
    hood Λ (boxAt Λ z s) r ⊆ each Λ (2*r) z := by
  intro x hx
  obtain ⟨i,q,y,e⟩ := mem_hood.mp hx
  exact in_each.mpr ⟨i,((in_each.mp (box_sub Λ z s y)).2.trans e).mono (by omega)⟩

end Direct
end Gibbs
