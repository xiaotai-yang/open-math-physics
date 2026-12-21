import ThermalSeparability.Bridge.Restriction

/-! One middle cut suffices. Use the PPT conclusion to its left,
the signed comparison to its right and the true partial trace at
the last step. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)


variable {q B T K : ℝ} {m : ℕ} {H : Λ.Local R b}

theorem ppt_pos : 0 < pptConstant := by
  have := infoConstant_pos
  unfold pptConstant Columns.pptCost;positivity

theorem ppt_memory (P : Strip Λ G A (4*m) p) (w : Zone H m p q B T K)
    (ha : A.Nonempty) (hg : G.Nonempty) (h : Disjoint A G) (g : C ⊆ G) :
    PPTApprox (memory H.σ h g) (pptConstant*B*q) := by
  have v := (both P w le_rfl hg ha (external_reference H.σ h)).1
  have a : PPTApprox (external H.σ h) (pptConstant*B*q) := v.flip.congr (by
    rw [flipState,State.relabel_mat,flipState,State.relabel_mat];rfl)
  exact a.relabel (Equiv.refl _) (labels g)

theorem signed_other (P : Strip Λ Gᶜ C (4*m) p) (w : Zone H m p q B T K)
    (hp : (Gᶜ).Nonempty) (hc : C.Nonempty) (h : Disjoint A G) (g : C ⊆ G) :
    Comparison (physical (vector H.σ g)) (2*(29*B*q)) := by
  have hb := w.large
  have hq := w.pos
  obtain ⟨η,he,r⟩ := other_reference H.σ h g
  rw [←he]
  exact (both P w le_rfl hp hc r).2.to_comparison (by positivity)

def price (a b : ℝ) := a + 8*√(2*a) + 2*(2*√(4*b)+b)
def finalCost := price pptConstant 58

theorem final_pos : 0 < finalCost := by
  have := ppt_pos
  unfold finalCost price;positivity

theorem squeeze (hb : 1 ≤ B) (hq : 0 < q) (hs : q ≤ 1) :
    price (pptConstant*B*q) (2*(29*B*q)) ≤ finalCost*B*√q := by
  have h : q ≤ √q := le_sqrt_of_sq_le (by nlinarith)
  have h' : √B ≤ B := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have ha := ppt_pos
  have hB := zero_lt_one.trans_le hb
  unfold price finalCost
  rw [show 2*(pptConstant*B*q) = 2*pptConstant*(B*q) by ring,
    show 4*(2*(29*B*q)) = 4*58*(B*q) by ring,
    sqrt_mul (by positivity : 0 ≤ 2*pptConstant),
    sqrt_mul (by norm_num : (0:ℝ) ≤ 4*58),sqrt_mul hB.le]
  calc
    _ ≤ pptConstant*B*√q + 8*(√(2*pptConstant)*(B*√q)) +
        2*(2*(√(4*58)*(B*√q))+2*(29*B*√q)) := by gcongr
    _ = _ := by unfold price; ring

theorem combine (P : Strip Λ G A (4*m) p) (Q : Strip Λ Gᶜ C (4*m) p)
    (w : Zone H m p q B T K) (ha : A.Nonempty) (hc : C.Nonempty)
    (dis : Disjoint A C) (h : Disjoint A G) (g : C ⊆ G) :
    Approx (joint Λ H.σ dis) (finalCost*B*√q) := by
  have hb := w.large
  have hq := w.pos
  have he := ppt_pos
  have a := ppt_memory P w ha (hc.mono g) h g
  have e : A ⊆ Gᶜ := fun _ x => mem_compl.mpr (disjoint_left.mp h x)
  have s := signed_other Q w (ha.mono e) hc h g
  have t := conversion (by positivity : 0 < 2*(29*B*q))
    (repair a (by positivity)) (vector H.σ g) (purifies H.σ h g) s
  exact (t.congr (original H.σ h g dis)).mono (squeeze hb hq w.small)

end ThermalSeparability.Bridge
