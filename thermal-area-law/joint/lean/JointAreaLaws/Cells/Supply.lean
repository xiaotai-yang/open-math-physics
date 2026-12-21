import JointAreaLaws.Cells.Pieces

/-! A local interaction with an arbitrary site-dependent norm budget.
Keeping the budget local also controls the disturbance of the wires. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {D d : ℕ} {Λ : Box D d} {X : Type} [Fintype X] [DecidableEq X]

def Supply (e : X ≃ Λ.Config) (M : Op X) (f : Λ.Point → ℝ) :=
  ∃ T : Λ.Region → Op X,
    M = ∑ A,T A ∧ (∀ A,(T A).IsHermitian) ∧ (∀ A,Acts e A (T A)) ∧
    (∀ A,T A ≠ 0 → Λ.InRange A 1) ∧
    ∀ z,(∑ A : Λ.Region with z ∈ A,‖T A‖) ≤ f z

def debit (A : Λ.Region) (r : ℝ) (z : Λ.Point) : ℝ := if z ∈ A then r else 0
def atSite (u : Λ.Point) (r : ℝ) (z : Λ.Point) : ℝ := if z = u then r else 0

variable {e : X ≃ Λ.Config} {M N : Op X} {f g : Λ.Point → ℝ} {A : Λ.Region}

theorem Supply.mono (h : Supply e M f) (k : ∀ z,f z ≤ g z) : Supply e M g := by
  obtain ⟨T,hT,a,b,c,h⟩ := h
  exact ⟨T,hT,a,b,c,fun z => (h z).trans (k z)⟩

theorem Supply.add (h : Supply e M f) (k : Supply e N g) :
    Supply e (M+N) (fun z => f z + g z) := by
  obtain ⟨T,hT,a,b,c,h⟩ := h
  obtain ⟨U,hU,a',b',c',k⟩ := k
  refine ⟨fun A => T A + U A,by rw [sum_add_distrib,hT,hU],fun A => (a A).add (a' A),
    fun A => (b A).add (b' A),?_,?_⟩
  · intro A hn
    by_cases ht : T A = 0
    · simp only [ht,zero_add] at hn;exact c' A hn
    exact c A ht
  intro z
  refine (sum_le_sum (fun A _ => norm_add_le _ _)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (h z) (k z)

theorem Supply.zero (e : X ≃ Λ.Config) : Supply e 0 (fun _ => 0) :=
  ⟨fun _ => 0,by simp,fun _ => isHermitian_zero,fun _ => Acts.zero _ _,
    fun _ h => (h rfl).elim,fun _ => by simp⟩

theorem Supply.sum {I : Type} (s : Finset I) (P : I → Op X) (c : I → Λ.Point → ℝ)
    (h : ∀ i ∈ s,Supply e (P i) (c i)) :
    Supply e (∑ i ∈ s,P i) (fun z => ∑ i ∈ s,c i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Supply.zero e
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Supply.scale (h : Supply e M f) {t : ℝ} (ht : 0 ≤ t) :
    Supply e ((t:ℂ) • M) (fun z => t*f z) := by
  obtain ⟨T,hT,a,b,c,h⟩ := h
  refine ⟨fun A => (t:ℂ) • T A,by rw [hT,Finset.smul_sum],
    fun A => (a A).smul (by simp [IsSelfAdjoint]),fun A => (b A).smul _,?_,?_⟩
  · intro A hn
    exact c A fun he => hn (by simp only [he,smul_zero])
  intro z
  simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h z) ht

theorem Supply.term (hs : Acts e A M) (hm : M.IsHermitian) (ha : Λ.InRange A 1)
    {r : ℝ} (hn : ‖M‖ ≤ r) : Supply e M (debit A r) := by
  refine ⟨fun B => if A = B then M else 0,by simp,?_,?_,?_,?_⟩
  · intro B;dsimp only;split;exact hm;exact isHermitian_zero
  · intro B;dsimp only;split
    · subst B;exact hs
    exact Acts.zero _ _
  · intro B hb
    by_cases h : A = B
    · subst B;exact ha
    exact (hb (if_neg h)).elim
  intro z
  have he (B : Λ.Region) : ‖(if A = B then M else 0)‖ = if A = B then ‖M‖ else 0 := by
    split <;> simp
  simp only [he,sum_ite_eq,mem_filter,mem_univ,true_and,debit]
  split;exact hn;exact le_rfl

theorem range_pair {a b : Λ.Point} (h : Λ.distance a b ≤ 1) :
    Λ.InRange {a,b} 1 := by
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  have hr : Λ.distance b a = Λ.distance a b := by
    unfold Box.distance;exact sum_congr rfl fun _ _ => Nat.dist_comm _ _
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    first | exact h | exact hr.trans_le h | simp [Box.distance,Nat.dist]

theorem Supply.pair (a b : Λ.Point) (hs : Acts e {a,b} M) (hm : M.IsHermitian)
    (ha : Λ.distance a b ≤ 1) {r : ℝ} (hn : ‖M‖ ≤ r) :
    Supply e M (fun z => atSite a r z + atSite b r z) := by
  have hr := (norm_nonneg _).trans hn
  refine (Supply.term hs hm (range_pair ha) hn).mono ?_
  intro z
  simp only [debit,atSite,mem_insert,mem_singleton]
  split_ifs <;> first | linarith | tauto

theorem Supply.scalar (e : X ≃ Λ.Config) (c : ℝ) : Supply e ((c:ℂ) • 1) (fun _ => 0) := by
  have h := Supply.term ((Acts.one e ∅).smul (c:ℂ))
    (isHermitian_one.smul (by simp [IsSelfAdjoint]))
    (by intro i hi;simp at hi) le_rfl
  simpa [debit] using h

theorem Supply.near {a b : Λ.Point} {F : Ends X} (h : Supply e M f) (hf : EndsAt e a b F) :
    F.Near M (f a + f b) := by
  obtain ⟨T,rfl,_,hs,_,hn⟩ := h
  let c (A : Λ.Region) := debit A ‖T A‖ a + debit A ‖T A‖ b
  have he (A : Λ.Region) (_ : A ∈ univ) : F.Near (T A) (c A) := by
    unfold c debit
    split_ifs with h1 h2
    · exact F.near_norm (le_add_of_nonneg_right (norm_nonneg _))
    · exact F.near_norm (by simp)
    · exact F.near_norm (by simp)
    rw [add_zero];exact (hf.clear (hs _) h1 ‹b ∉ A›).near
  refine (Ends.near_sum _ _ _ he).mono ?_
  simp only [c,debit,sum_add_distrib,← sum_filter]
  exact add_le_add (hn a) (hn b)

theorem Supply.realize [Nonempty X] (h : Supply e M f) {H : Energy X} (hM : H.mat = M)
    {b : ℝ} (hb : ∀ z,f z ≤ b) :
    ∃ K : Λ.Local 1 b, K.σ = H.gibbs.relabel e.symm := by
  obtain ⟨T,hT,ha,hs,hr,hn⟩ := h
  refine ⟨⟨H.relabel e.symm,fun A => renameOp e.symm (T A),?_,
    fun A => embed_hermitian _ (ha A),hs,?_,?_⟩,Energy.relabel_gibbs _ _⟩
  · rw [Energy.relabel_mat,hM,hT,← map_sum];rfl
  · intro A hg
    exact hr A (fun he => hg (by simp only [he,map_zero]))
  intro z
  simp only [ren_norm]
  exact (hn z).trans (hb z)

end JointAreaLaws.Cells
