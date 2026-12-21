import ThermalSeparability.Signals.Factorization

/-! Split the dynamics at short times without any dependence on
the volume of the two end regions. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

open JointAreaLaws.Box.Window Strip
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {F : I → Op Λ.Config} {G : J → Op Λ.Config} {q B K t T : ℝ}
  (P : Strip Λ A C l p)

theorem unsplit (Λ : Box D d) (A : Λ.Region) (U : Op (Λ.Basis A × Λ.Basis Aᶜ)) :
    splitAt Λ A (renameOp (Λ.split A).symm U) = U := by
  ext i j : 1
  simp [splitAt,renameOp]

theorem split_hs (Λ : Box D d) (A : Λ.Region) (X : Op Λ.Config) :
    matHsNorm (splitAt Λ A X) = matHsNorm X := hs_reindex X _ _

theorem empty_basis (Λ : Box D d) : Subsingleton (Λ.Basis ∅) :=
  ⟨fun _ _ => funext fun i => (notMem_empty _ i.property).elim⟩

include P in
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem short (H : Λ.Local R b) (hR : 0 < R) (hb : 1 ≤ b)
    (hs : 64*R ≤ l) (hl : 8*b ≤ l) (he : Canonical.EntropyBound Λ H.σ (K*b))
    (hK : 0 ≤ K) (h₁ : Analysis.loss*(K*p) ≤ B)
    (h₂ : 16*(128*R^2*siteCost D d R*p) ≤ B) (hq : 0 < q) (hq' : q ≤ 1)
    (ha : InRegion A F) (hc : InRegion C G) :
    ShortRotations H.σ F G q B := by
  have hd : Disjoint A C := (P.disjoint_end l).mono_right (P.end_outside le_rfl)
  have ht : 0 ≤ b := by linarith
  let L := Canonical.manyCuts P R
  have hn : L ≠ [] := List.length_pos_iff.mp (by
    unfold L
    rw [Canonical.many_length]
    exact (Canonical.early_length hR hs).1)
  let Q := frame (show Disjoint A (∅:Λ.Region) from disjoint_empty_right _)
  letI : Subsingleton Q.R := empty_basis Λ
  have hQ : ∀ M ∈ L, M.Before Q := by
    intro M hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact frame_before _ _ (empty_subset _)
  have a : Analysis.loss * Rotation.bill (Λ.onCut A H.σ) Q L ≤ B := by
    apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left _ Analysis.loss_pos.le
    refine Canonical.bill_average hn ?_
    intro M hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨u,v⟩ := Canonical.early_mem hi
    have y := Canonical.info P H.σ he hK hb hl u (by omega)
    have m := cmi_pos H.σ H.E.faithful (show Disjoint A (∅:Λ.Region) from disjoint_empty_right _)
    have k : Typical.residue (Λ.onCut A H.σ) Q + S (right (Λ.onCut A H.σ)) -
        S (Λ.onCut A H.σ) = Λ.cmi H.σ A ∅ := residue_eq _ _
    linarith only [y,m,P.residue_front H.σ i,k]
  have e : 16*toll D d R p L.length b ≤ B*(L.length:ℝ)^2 := by
    unfold L
    rw [Canonical.many_length]
    have z := Canonical.partial_toll (D:=D) (d:=d) (p:=p) hR hs ht (by linarith : b ≤ l) le_rfl
    linarith only [z,mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((Canonical.early R l).length:ℝ))]
  obtain ⟨c,k,m⟩ := factors (faithful_relabel H.E.faithful (Λ.split A))
    (Canonical.many_nested P R) hn hQ (Canonical.early_before P hd R)
    (Canonical.early_budget P H ht) (toll_nonneg ht) a e hq hq'
  refine ⟨c,k,?_⟩
  intro t h
  obtain ⟨U,V,hu,hv,hU,r,s⟩ := m t h
  let X := renameOp (Λ.split A).symm U
  have x : splitAt Λ A X = U := unsplit _ _ _
  have y : Λ.Supported Cᶜ X := (add_range hd _).mp (by rw [x];exact hU)
  refine ⟨X,Λ.alg Aᶜ V,embed_unitary _ hu,embed_unitary _ hv,
    fun i => (ha i).comm ⟨_,rfl⟩ disjoint_compl_right,
    fun j => y.comm (hc j) disjoint_compl_left,?_,?_⟩
  · rw [←split_hs Λ A,map_mul,map_sub,map_mul,split_right,x]
    rw [ThermalSeparability.cp_relabel,State.relabel_eval] at r
    exact r
  · rw [←split_hs Λ A,map_sub,map_mul,map_mul,x]
    rw [State.relabel_eval] at s
    exact s

end ThermalSeparability.Signals
