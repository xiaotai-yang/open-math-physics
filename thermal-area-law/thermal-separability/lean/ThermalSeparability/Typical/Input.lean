import ThermalSeparability.Typical.Initial

/-! The whole input. Append the typical projections from the left
end outwards, updating the supported range and the error at each step. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable [Nonempty A] {ρ : State (A × B)} {P : ℕ → Powers.Site B}
  {s : ℕ → ℝ} {w δ ε t : ℝ} {m : ℕ} {L : List ℕ}

def rails (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (P : ℕ → Powers.Site B)
    (i : ℕ) : Cut (A × (A × B)) := ((P i).add A).expand A

def ordered (P : ℕ → Powers.Site B) (L : List ℕ) :=
  L.Pairwise fun i j => (P i).Before (P j)

def spend (L : List ℕ) (s : ℕ → ℝ) := (L.map s).sum

def price (s : ℕ → ℝ) (m : ℕ) (w δ : ℝ) (i : ℕ) := w*(m*(s i+δ)+1)

theorem chain {M : Op (A × B)} (hs : ∀ i ∈ L, 0 ≤ s i)
    (h : ∀ i ∈ L, Profile ((P i).red (right ρ)) m (s i) δ ε)
    (hn : ordered P L) (hw : 0 < w) (hb : w ≤ 1) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hM : ∀ i ∈ L, ((P i).add A).Contains M)
    (ht : matHsNorm (ρ.eval sqrt - ρ.eval sqrt*M) ≤ t) :
    ∃ T : Op B, gram (fold M * T) ≤ gram (fold M) ∧
      Stored (fold M*T) (waiting w (L.map (rails A P))) (spend L (price s m w δ)) ∧
      matHsNorm (ρ.eval sqrt - ρ.eval sqrt*(M*sndOp A B T)) ≤ t + L.length*ε := by
  induction L generalizing M t with
  | nil =>
    refine ⟨1,by rw [Matrix.mul_one],?_,?_⟩
    · exact Stored.nil _
    · simpa using ht
  | cons i L ih =>
    rw [ordered,List.pairwise_cons] at hn
    obtain ⟨E,hE⟩ := (h i List.mem_cons_self).1
    let Q := (P i).inc E
    let D := sndOp A B Q
    have hq := hE.proj.lift (P i).inc
    have hg := hq.lift (sndOp A B)
    have hx : (ρ.mean (1-D)).re ≤ ε^2 := by
      unfold D Q
      rw [←map_one (sndOp A B),←map_sub,mean_snd,←map_one (P i).inc,←map_sub,Site.mean]
      exact hE.small
    have he' := right_error hg hx he ht
    have hd : ((P i).add A).Contains D := ⟨_,(P i).add_snd E⟩
    have ht' (j) (hj : j ∈ L) : ((P j).add A).Contains (M*D) :=
      (hM j (List.mem_cons_of_mem _ hj)).mul (hd.mono (hn.1 j hj).add)
    have h₁ (j) (hj : j ∈ L) := h j (List.mem_cons_of_mem _ hj)
    have hk (j) (hj : j ∈ L) := hs j (List.mem_cons_of_mem _ hj)
    obtain ⟨T,hT,st,tail⟩ := ih hk h₁ hn.2 ht' he'
    have g := keep (hM i List.mem_cons_self) hE.proj hE.rank
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hs i List.mem_cons_self) hδ)) hw hb
    change Stored (fold (M*sndOp A B Q)) _ _ at g
    rw [fold_right] at g
    refine ⟨Q*T,?_,?_,?_⟩
    · unfold D at hT
      rw [fold_right] at hT
      rw [←Matrix.mul_assoc]
      exact hT.trans (column_gram hq)
    · unfold D at st
      rw [fold_right] at st
      rw [←Matrix.mul_assoc]
      exact (g.mul T).append st
    · unfold D at tail
      rw [Matrix.mul_assoc M,←map_mul] at tail
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      apply tail.trans; linarith

theorem make_input {i : ℕ} {r : ℝ} (hp : Profile (((P i).add A).red ρ) m r δ ε)
    (hf : Profile ((P i).red (right ρ)) m (s i) δ ε)
    (hs : ∀ j ∈ L, 0 ≤ s j) (h : ∀ j ∈ L, Profile ((P j).red (right ρ)) m (s j) δ ε)
    (hn : ordered P (i::L)) (hw : 0 < w) (hb : w ≤ 1) (hδ : 0 ≤ δ) (he : 0 ≤ ε) :
    ∃ W : Matrix (A × (A × B)) B ℂ,
      Stored W (waiting w (L.map (rails A P))) (spend L (price s m w δ)) ∧
      gram W ≤ (exp (m*(r+δ)-m*(s i-δ)):ℂ) • 1 ∧
      matHsNorm (fold (ρ.eval sqrt)-sndOp A (A × B) (ρ.eval sqrt)*W) ≤ (2+L.length)*ε := by
  obtain ⟨_,hp⟩ := hp.1
  obtain ⟨_,hf⟩ := hf.1
  obtain ⟨M,hm,hg,ht⟩ := first hp hf he
  rw [ordered,List.pairwise_cons] at hn
  obtain ⟨T,hT,st,tail⟩ := chain hs h hn.2 hw hb hδ he (fun _ hj => hm.mono (hn.1 _ hj).add) ht
  refine ⟨_,st,hT.trans hg,?_⟩
  rw [←fold_right,←fold_left,←fold_sub,fold_norm,add_mul]
  exact tail

end ThermalSeparability.Typical
