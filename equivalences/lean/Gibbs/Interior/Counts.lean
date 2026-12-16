import Gibbs.Interior.Telescope

/-! # Bound the sum of all the local energies by the enlarged energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}
variable {H : Sample d} {F : Family d} {G : Layout d} {J C D₀ c₀ : ℝ}
  {w : Vacuum ((Layout.data d).pair G)} {U₀ : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {L : Op (Block H)}
  {K : Energy (Bits Λ)} {ξ : State (Patch.Rep Λ)}

def charge (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ)) (z : Site d) :=
  if h : z ∈ Λ then wt ξ (Parent.termAt K ⟨z,h⟩) else 0

lemma charge_nonneg (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ)) (z : Site d) :
    0 ≤ charge K ξ z := by
  unfold charge
  split
  · exact (Complex.nonneg_iff.mp (ξ.mean_nonneg (Parent.termAt_psd _ _))).1
  exact le_rfl

lemma measured (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ)) (j : S ⊆ Λ) :
    wt ξ (Parent.region K S) = ∑ z ∈ S, charge K ξ z := by
  rw [wt,Parent.region,Parent.mean_sum,Complex.re_sum]
  have h : S = Λ.filter (fun x => x ∈ S) := by
    ext x
    rw [mem_filter]
    exact ⟨fun u => ⟨j u,u⟩,And.right⟩
  conv_rhs => rw [h,sum_filter,←sum_coe_sort]
  refine sum_congr rfl fun x _ => ?_
  by_cases u : x.val ∈ S
  · simp only [if_pos u,charge,dif_pos x.property,wt]
  simp [u,State.mean]

lemma count (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ)) (i : I ⊆ S)
    (j : S ⊆ Λ) (l : hood Λ I (7*s) ⊆ S) :
    ∑ z ∈ I, wt ξ (Parent.region K (boxAt Λ z s)) ≤ vol d (7*s) * wt ξ (Parent.region K S) := by
  rw [measured K ξ j]
  refine le_trans ?_ (overlap i l (charge K ξ) (charge_nonneg K ξ))
  refine sum_le_sum fun z _ => ?_
  rw [measured K ξ (show boxAt Λ z s ⊆ Λ from hood_sub)]
  exact sum_le_sum_of_subset_of_nonneg (box_sub _ _ _) fun _ _ _ => charge_nonneg _ _ _

end Gibbs.Interior
