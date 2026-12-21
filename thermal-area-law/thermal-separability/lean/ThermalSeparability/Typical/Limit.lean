import ThermalSeparability.Typical.Replication

/-!
The asymptotic step uses ordinary inequalities of real numbers. First
let the number of copies grow at fixed tolerance. Then take arbitrarily
small tolerances. The number of cuts remains fixed in both limits.
-/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable [Nonempty A] [Nonempty B] {ρ : State (A × B)} {p : ℕ → Powers.Site B}
  {δ ε x w K : ℝ} {m i : ℕ} {I J : List ℕ}

theorem bounded_growth {x y : ℝ} (h : ∀ᶠ m : ℕ in atTop, (m:ℝ)*x ≤ y) : x ≤ 0 := by
  by_contra! hp
  obtain ⟨m,hm,hn⟩ := (h.and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (y/x)))).exists
  exact hm.not_gt ((div_lt_iff₀ hp).mp hn)

theorem with_tolerance (hr : ρ.Faithful) (hx : ∀ j ∈ I++J, x ≤ residue ρ (p j))
    (hn : ordered p (i::(I++J))) (hw : 0 < w) (hb : w ≤ 1/2)
    (hI : I.length*w = 1/2) (hJ : J.length*w = 1)
    (hk : Expense ρ p (I++J) K) (hK : 0 ≤ K) (hδ : 0 < δ) :
    x/2 + (x + S (right ρ) - S ρ) - residue ρ (p i)/2 - 8*K*w^2 - 6*δ ≤ 0 := by
  let L := I++J
  let ε := (1/2:ℝ) / (2+2*(L.length:ℝ))
  have he : 0 < ε := by unfold ε;positivity
  have he' : (2 + 2*(L.length:ℝ))*ε ≤ 1/2 :=
    le_of_eq (mul_div_cancel₀ _ (by positivity : (2:ℝ)+2*(L.length:ℝ) ≠ 0))
  have h0 := eventually_ready (((p i).add A).red ρ) hδ he
  have h1 := together_ready (fun j => (p j).L)
    (fun j => (p j).red (right ρ)) (i::L) hδ he
  have hp := together_ready (fun j => (((p j).add A).skip A).L)
    (fun j => (((p j).add A).skip A).red (output ρ)) I hδ he
  have hg := together_ready (fun j => (((p j).add A).add A).L)
    (fun j => (((p j).add A).add A).red (output ρ)) J hδ he
  apply bounded_growth (y:=2+log 2)
  filter_upwards [h0,h1,hp,hg] with m h₀ h₁ h₂ h₃
  exact estimate (P:=fun j => parallel m (p j)) (s:=fun j => bufferEntropy ρ (p j))
    (block_faithful hr m) (fun _ _ => buffer_nonneg _ _) (block_front h₀)
    (fun j hj => block_back (h₁ j hj))
    (fun j hj => block_small (h₂ j hj) (hx j (List.mem_append.mpr (Or.inl hj))))
    (fun j hj => block_big (h₃ j hj) (hx j (List.mem_append.mpr (Or.inr hj))))
    (block_ordered hn m) hw hb hI hJ hδ.le he.le he' (hk m) hK

theorem entropy_difference (hr : ρ.Faithful) (hx : ∀ j ∈ I++J, x ≤ residue ρ (p j))
    (hn : ordered p (i::(I++J))) (hw : 0 < w) (hb : w ≤ 1/2)
    (hI : I.length*w = 1/2) (hJ : J.length*w = 1)
    (hk : Expense ρ p (I++J) K) (hK : 0 ≤ K) :
    x + S (right ρ) - S ρ ≤ (residue ρ (p i) - x)/2 + 8*K*w^2 := by
  apply le_of_forall_pos_le_add
  intro ε he
  linarith only [with_tolerance hr hx hn hw hb hI hJ hk hK (show 0 < ε/6 by positivity)]

end ThermalSeparability.Typical
