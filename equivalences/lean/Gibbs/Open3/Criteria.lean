import Gibbs.Open3.Partition

/-!
# Criteria in the exact global and open-cut conventions

OnsiteZeros is stronger than failure of ZeroFree. It records a witness at
range zero for every positive radius, including its nonzero commutator.
-/
noncomputable section
namespace Gibbs.Open3
variable {d : ℕ} {F G : Family d}

def OnsiteZeros (F : Family d) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S ∈ F, ∃ V : Interaction d,
    RangeOn S.sites V 0 ∧ Incident S.sites V δ ∧
    partition (S.energy.mat + total S.sites V) = 0 ∧
    ¬ Commute S.energy.mat (total S.sites V)

lemma OnsiteZeros.mono (z : OnsiteZeros F) (h : F ⊆ G) : OnsiteZeros G := by
  intro δ p
  obtain ⟨S,i,w⟩ := z δ p
  exact ⟨S,h i,w⟩

lemma OnsiteZeros.failure (z : OnsiteZeros F) : ¬ ZeroFree F := by
  intro q
  obtain ⟨δ,p,w⟩ := q 0
  obtain ⟨S,i,V,r,b,e,_⟩ := z δ p
  exact w S i V r b e

/-- It suffices that the gain dominates every fixed multiple of m times
the boundary error along a cofinal set of samples. -/
def CofinalComparison (F : Family d) : Prop :=
  ∃ t K C : ℝ, 0 < t ∧ t < 1 ∧ 1 ≤ K ∧ 1 ≤ C ∧
    ∀ N Q : ℝ, ∃ S ∈ F, ∃ (P : Paths d) (m L A Γ : ℝ) (Φ : ℂ → ℂ),
      N ≤ m ∧ Q*m*L < A ∧ Comparison S P t m K L A C Γ Φ

theorem CofinalComparison.zeros (h : CofinalComparison F) : OnsiteZeros F := by
  obtain ⟨t,K,C,a,b,k,c,q⟩ := h
  obtain ⟨N,B,n,p,l⟩ := Paths.W_small (d := d) a b
  intro δ y
  obtain ⟨S,f,P,m,L,A,Γ,Φ,r,s,u⟩ := q (max (max 1 N) (B/δ)) (cost K C)
  have i : 1 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans r)
  have j : N ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans r)
  have z : B / δ ≤ m := (le_max_right _ _).trans r
  obtain ⟨v,w,e,g,x,o⟩ := u.zero k c i s (fun w h => (l m j w h).1)
  refine ⟨S,f,P.W t m w v,P.W_range _ _ _ _ _,?_,x,o⟩
  have cost_le : B/m ≤ δ := (div_le_iff₀ (by linarith : 0 < m)).mpr
    (by linarith [(div_le_iff₀ y).mp z])
  exact fun i a => ((l m j w g).2 v e P S.sites i a).trans cost_le

/-- Apply a global zero witness and the estimate on all open cuts at once. -/
theorem two_columns (r : Robust (localize F)) (n : OnsiteZeros F) :
    (Robust F ∧ ¬ ZeroFree F) ∧ Robust (localize F) ∧ ¬ ZeroFree (localize F) :=
  ⟨⟨r.weaken (subset_localize _),n.failure⟩,r,(n.mono (subset_localize _)).failure⟩

end Gibbs.Open3
