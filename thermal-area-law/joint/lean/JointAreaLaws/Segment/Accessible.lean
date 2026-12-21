import JointAreaLaws.Segment.Port

/-! An exact left/right realization of the conditional query at every group, including the two endpoints and one-group intervals. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Cells Stitch Conditioning Search
variable {I X Y Z A B C D : Type} [LinearOrder I] [Fintype I]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D]
    {H : Line I X Y Z} {e : Y ≃ A × B} {f : Z ≃ C × D} {b w : ℝ}
    {P : I → Field.Pair Y Z} (i : I)

def Admits (e : Y ≃ A × B) (R : Op (X × Y)) (u : ℝ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (L : Op (J × Y)) (b : ℝ),
    Port e L b → Window L R u

theorem Edges.accessible (h : Edges H e f b) (hp : Legal P) (hw : 0 < w)
    {R : Op (X × Y)} {S : Op (X × Z)} {u v c a g : ℝ}
    (hl : Admits e R u) (hr : Admits f S v) (hk : H.site i = center R S)
    (hc : ‖H.site i‖ ≤ c) (ha : 4*(2*b+c+log (Fintype.card (Y × Z))) ≤ a)
    (hg : u+v+1 ≤ g) : Splittable H w a g P i := by
  obtain ⟨M,N,U,V,hm,hn,hu,hv,hU,hV,he⟩ := h.total i
  let M' := exterior H P (fun t : Past i => t.val) M w
  let N' := exterior H P (fun t : Future i => t.val) N w
  have hM := exterior_h H hp (fun t : Past i => t.val) hm w
  have hN := exterior_h H hp (fun t : Future i => t.val) hn w
  have hs : Split H w P i (coupled e M' U) (coupled f N' V) (flags i) (config i) := by
    refine ⟨coupled_h _ hM hu,coupled_h _ hN hv,?_⟩
    intro s t K
    change cut i X Y Z (insertAt H P i (flags i (s,t)).val K) -
      (toll w (flags i (s,t)).val:ℂ) • 1 = _
    rw [sites,he,toll_pair,Complex.ofReal_add,add_smul,assemble]
    simp only [coupled,M',N',exterior,map_add,map_sub,map_smul,map_one,wp,ep,farL,farR,edgeL,
      edgeR,StarAlgHom.comp_apply]
    abel
  have pl := port e hM hu hU
  have pr := port f hN hv hV
  rw [hk] at hc
  obtain ⟨E,hb⟩ := chamber pl pr hc
  exact hs.splittable hp hw (hl _ _ _ pl) (hr _ _ _ pr) hk E _ (hb.trans ha) hg

theorem admits {u k : ℕ} {W : Fin k → Type}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {M : Op (Space A B W)} {R : Op (X × B)}
    (hr : R.IsHermitian) (hm : M.IsHermitian) (hs : Net.LocalSum M b)
    (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : k = 8*(2*u)) :
    Admits (fstView A B W) (couple (extend X (sndView A B W) R) M)
      (allowance (Space A B W) b u) := by
  intro J _ _ _ L _ h
  obtain ⟨N,hn,rfl⟩ := h.1
  exact Search.window hn hr hm hs hc hu hk


end JointAreaLaws.Segment
