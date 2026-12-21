import JointAreaLaws.Distill.Hash

/-! Keep only the positions jointly heralded by the two parties.
The choice of which positions to retain may depend on all classical flags. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I J K O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O] [Nonempty O]

def pull (f : I → J) (e : Label J) : Label I := (e.1 ∘ f,e.2 ∘ f)

def order (f : I ≃ J) : Str I ≃ Str J where
  toFun x := x ∘ f.symm
  invFun y := y ∘ f
  left_inv x := funext fun i => by simp
  right_inv y := funext fun j => by simp

omit [DecidableEq I] [DecidableEq J] in
theorem order_bell (f : I ≃ J) (e : Label J) :
    (fun z : Label I => bell e (order f z.1,order f z.2)) = bell (pull f e) := by
  funext z
  have he : order f z.1 + order f z.2 = e.1 ↔ z.1+z.2 = (pull f e).1 :=
    by
      change order f (z.1+z.2)=e.1 ↔ z.1+z.2=(order f).symm e.1
      exact (order f).eq_symm_apply.symm
  have hc : chi e.2 (order f z.1) = chi (pull f e).2 z.1 := by
    rw [chi,← f.sum_comp (fun j => e.2 j * order f z.1 j)]
    simp [chi,order,pull]
  simp only [bell,he,hc]

omit [Nonempty O] in
theorem Corrects.ordering (f : I ≃ J) {g : Label I → Prop} (hc : Corrects O g) :
    Corrects O (fun e => g (pull f e)) := by
  obtain ⟨p,hp,h⟩ := hc
  refine ⟨_,hp.reindex (order f) (order f),?_⟩
  intro e he
  rw [order_bell];exact h _ he

def removeFirst (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :=
  Instrument.slice (Equiv.sumArrowEquivProdArrow I J B2).symm

theorem split_bell (e : Label (I ⊕ J)) (p : Label I) :
    (removeFirst I J).both (removeFirst I J) p (bell e) =
      bell (pull Sum.inl e) p • bell (pull Sum.inr e) := by
  funext q
  change bell e (pair p.1 q.1,pair p.2 q.2) = _
  have he : pair p.1 q.1 + pair p.2 q.2 = e.1 ↔
      p.1+p.2=(pull Sum.inl e).1 ∧ q.1+q.2=(pull Sum.inr e).1 := halves _ _
  simp only [Pi.smul_apply,smul_eq_mul,bell,he,chi_pair]
  by_cases h : p.1+p.2=(pull Sum.inl e).1 <;> by_cases g : q.1+q.2=(pull Sum.inr e).1 <;>
    simp [h,g]
  rfl

theorem Corrects.discard (I : Type) [Fintype I] [DecidableEq I] {g : Label J → Prop}
    (hc : Corrects O g) : Corrects O (fun e : Label (I ⊕ J) => g (pull Sum.inr e)) := by
  obtain ⟨p,hp,h⟩ := hc
  refine ⟨_,LOCC.round (removeFirst I J) (removeFirst I J) (fun _ => p) (fun _ => hp),?_⟩
  intro e he
  apply sum_eq_zero
  intro z _
  rw [split_bell];exact hp.scaled _ _ (h _ he)

theorem Corrects.restrict (f : I ↪ J) {g : Label I → Prop} (hc : Corrects O g) :
    Corrects O (fun e : Label J => g (pull f e)) := by
  classical
  let D := {j : J // j ∉ Set.range f}
  let h : D ⊕ I ≃ J := (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range f)))
  exact (hc.discard D).ordering h

def clean (e : Label I) (i : I) := e.1 i=1 ∧ e.2 i=1
instance (e : Label I) : DecidablePred (clean e) := by unfold clean;infer_instance

def mistakes (S : Finset I) (e : Label I) : ℕ := (S.filter fun i => ¬clean e i).card

def good (S : Finset I) (t : ℕ) (e : Label I) := 96*t ≤ S.card ∧ mistakes S e ≤ t
instance (S : Finset I) (t : ℕ) : DecidablePred (good S t) := by unfold good;infer_instance

omit [Fintype I] [DecidableEq J] in
theorem select_weight {S : Finset I} (f : J ↪ I) (hf : ∀ j,f j ∈ S) (e : Label I)
    (v : Str I) (hv : ∀ i, clean e i → v i = 1) :
    weight (v ∘ f) ≤ mistakes S e := by
  unfold weight mistakes
  rw [← card_image_of_injective _ f.injective]
  refine card_le_card ?_
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨hf j,fun h => (mem_filter.mp hj).2 (hv _ h)⟩

theorem pool (S : Finset I) {t : ℕ} (ht : 0 < t) :
    Corrects (Str (Fin (32*t))) (good S t) := by
  by_cases hs : 96*t ≤ S.card
  · let A := Fin (32*t)
    let W := A ⊕ A ⊕ A
    have hw : Fintype.card W ≤ Fintype.card S := by
      simp only [W,A,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe];omega
    obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le hw
    let f : W ↪ I := k.trans (Function.Embedding.subtype _)
    have hf (j) : f j ∈ S := (k j).property
    apply ((css ht (Fintype.card_fin _)).restrict f).mono
    intro e he
    exact ⟨(select_weight f hf e e.1 (fun _ h => h.1)).trans he.2,
      (select_weight f hf e e.2 (fun _ h => h.2)).trans he.2⟩
  obtain ⟨g,hg⟩ := LOCC.fallback (Str I) (Str I) (Str (Fin (32*t)))
  exact ⟨g,hg,fun _ h => (hs h.1).elim⟩

end JointAreaLaws.Distill
