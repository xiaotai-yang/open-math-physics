import ThermalSeparability.Repetition.Layout

/-! In the repeated test one may always test a low-scoring pair next.
No averaging over permutations, or over measurement histories, is needed. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U V A B E F X Y : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
  [Fintype E] [Fintype F] [Fintype X] [Fintype Y]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] [DecidableEq X] [DecidableEq Y]
  {M G : Op (U × V)} {n : ℕ} {T : Op (A × B)}

theorem Found.relabel {p : X ≃ A} {q : Y ≃ B} {ρ : State (X × Y)} {h : ℝ}
    (hf : Found G M T n (ρ.relabel (p.prodCongr q).symm) h) :
    Found G M (T.submatrix (p.prodCongr q) (p.prodCongr q)) n ρ h := by
  obtain ⟨E,F,fe,ff,de,df,a,b,L,k,rfl,hk,he,hs⟩ := hf
  refine ⟨E,F,fe,ff,de,df,a.trans p.symm,b.trans q.symm,L,k,rfl,hk,?_,?_⟩
  · rw [←he]
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [submatrix_apply]
  · rw [State.mean] at hs ⊢
    have hm : (left (splitState ρ (a.trans p.symm) (b.trans q.symm))).mat =
        (left (splitState (ρ.relabel (p.prodCongr q).symm) a b)).mat := by
      ext i j : 1
      rw [split_entry,split_entry,State.relabel_mat]
      rfl
    rwa [hm]

def High (d n : ℕ) (ρ : State (A × B)) (b : ℝ) :=
  ∃ f : Panel A B, Family A d n f ∧ b ≤ f ρ.mat

theorem High.relabel {p : X ≃ A} {q : Y ≃ B} {ρ : State (X × Y)} {d : ℕ} {b : ℝ}
    (h : High d n (ρ.relabel (p.prodCongr q).symm) b) : High d n ρ b := by
  obtain ⟨f,hf,h⟩ := h
  let a := (putUnit A).trans p.symm
  let c := (putUnit B).trans q.symm
  have he := Family.join c (family_lift hf a) (Family.idle (R := X) (d := d) (W := Unit))
  refine ⟨_,he,?_⟩
  have eq : readL B a (read X c ρ.mat) = (ρ.relabel (p.prodCongr q).symm).mat := by
    ext i j : 1
    simp only [readL_apply,read_apply,Fintype.sum_unique,State.relabel_mat]
    rfl
  simp only [plus,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,add_zero,eq]
  exact h

theorem select_or_high (ht : Copies G n T) (hm : Admissible M) {h : ℝ}
    (hh : productBound M h) {b : ℝ} (hb : 0 ≤ b) (ρ : State (A × B)) :
    Found G M T n ρ (h+b) ∨ High (Fintype.card V) n ρ (n*b^2) := by
  induction ht with
  | idle =>
    exact Or.inr ⟨_,Family.idle,by simp⟩
  | @relabel A B X Y _ _ _ _ _ _ _ _ n T hT p q ih =>
    exact (ih (ρ.relabel (p.prodCongr q).symm)).imp Found.relabel High.relabel
  | @next A B _ _ _ _ n T ht ih =>
    by_cases hx : ((left (regroup ρ)).mean M).re ≤ h+b
    · exact Or.inl ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,
        Equiv.refl _,Equiv.refl _,T,n,rfl,ht,rfl,hx⟩
    rcases ih (right (regroup ρ)) with he|⟨f,hf,ht'⟩
    · exact Or.inl (Found.next he)
    right
    let g := advantage ((left (regroup ρ)).mean M).re h
    have hg : 0 ≤ g := le_max_left _ _
    have he : b^2 ≤ mark M g h (left (regroup ρ)).mat := by
      rw [show g = _ from rfl,mark_opt]
      apply pow_le_pow_left₀ hb
      exact le_trans (by linarith : b ≤ ((left (regroup ρ)).mean M).re-h) (le_max_right _ _)
    let p := Equiv.refl (U × A)
    let q := Equiv.refl (V × B)
    have h1 := family_lift (Family.leaf M g h le_rfl hm hh hg) p
    have h2 := family_lift hf (rev p)
    have h3 := Family.join q h1 h2
    rw [Nat.add_comm] at h3
    refine ⟨_, h3, ?_⟩
    have hL : (left (regroup ρ)).mat = readL V p (read (U × A) q ρ.mat) :=
      split_left ρ p q
    have hR : (right (regroup ρ)).mat = readL B (rev p) (read (U × A) (rev q) ρ.mat) :=
      split_right ρ p q
    simp only [plus,LinearMap.add_apply,LinearMap.comp_apply,←hL,←hR]
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem select (ht : Copies G n T) (hm : Admissible M) {h : ℝ} (hh : productBound M h)
    (ρ : State (A × B)) {b : ℝ} (hb : 0 ≤ b)
    (he : 80 * mutualInfo ρ < n*b^2) : Found G M T n ρ (h+b) := by
  exact (select_or_high ht hm hh hb ρ).resolve_right (by
    rintro ⟨f,hf,hf'⟩
    exact he.not_ge (hf'.trans (monogamy hf ρ)))

end ThermalSeparability.Repetition
