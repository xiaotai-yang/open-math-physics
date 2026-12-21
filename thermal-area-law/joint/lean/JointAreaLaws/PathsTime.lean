import JointAreaLaws.Generators

/-!
A finite path allows arbitrary durations of evolution and instantaneous
one-site unitary insertions. The duration of a concatenation is the sum of
the durations, including in the commutator estimate. No supremum over
time-dependent Hamiltonians and no regularity of such a supremum are needed.
-/
noncomputable section
namespace JointAreaLaws.Box.Window
open Matrix Gibbs CkgGap Real
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b)

abbrev Ops := Op Λ.Config
abbrev TestFn (Λ : Box D d) := Op Λ.Config →L[ℂ] ℂ

def Ordered (f : TestFn Λ) : Prop :=
  ∀ L M : Op Λ.Config, Λ.Supported W.AB L → Λ.Supported W.BC M →
    ‖L‖ ≤ 1 → ‖M‖ ≤ 1 → ‖f (L*M)‖ ≤ 1

def Before (L : Op Λ.Config) : Prop :=
  ∃ P Q : Op Λ.Config, Λ.Supported W.AB P ∧ Λ.Supported W.C Q ∧
    ‖P‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧ L = P*Q

def Post (M : Op Λ.Config) : Prop := Λ.Supported W.BC M ∧ ‖M‖ ≤ 1

/-- V is an evolution with the BC evolution removed on the right. -/
inductive Path : ℝ → Op Λ.Config → Prop
  | start : Path 0 1
  | run {s V} (v : Path s V) (h : ℝ) (hh : 0 ≤ h) :
      Path (s+h) (flow W.K h * V * flow W.T (-h))
  | kickA {s V i U} (v : Path s V) (hu : Λ.Gate i U) (hi : i ∈ W.A) : Path s (U*V)
  | kickBC {s V i U} (v : Path s V) (hu : Λ.Gate i U) (hi : i ∈ W.BC) :
      Path s (U*V*Uᴴ)

/-- A future segment, including the left test contraction. -/
inductive After : ℝ → Op Λ.Config → Prop
  | start {L} (h : W.Before L) : After 0 L
  | run {p L} (v : After p L) (h : ℝ) (hh : 0 ≤ h) : After (p+h) (L*flow W.K h)
  | kick {p L i U} (v : After p L) (hu : Λ.Gate i U) : After p (L*U)

variable {W} {s p t T : ℝ} {V L M U X Y : Op Λ.Config} {i : Λ.Point}

theorem contract {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Op ι}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

theorem norm_flow {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : Op ι} (hx : Xᴴ = -X) (t : ℝ) : ‖flow X t‖ ≤ 1 :=
  (opNorm_unitary (flow_unit hx t)).le

theorem Path.nonneg (v : W.Path s V) : 0 ≤ s := by
  induction v with
  | start => exact le_rfl
  | run _ _ h ih => exact add_nonneg ih h
  | kickA _ _ _ ih | kickBC _ _ _ ih => exact ih

theorem Path.norm (v : W.Path s V) : ‖V‖ ≤ 1 := by
  induction v with
  | start => exact norm_one.le
  | run _ h _ ih =>
    exact contract (contract (norm_flow W.K_star _) ih) (norm_flow (W.gen_star _) _)
  | kickA _ hu _ ih => exact contract hu.norm.le ih
  | kickBC _ hu _ ih => exact contract (contract hu.norm.le ih) hu.adjoint.norm.le

theorem Before.one (W : Λ.Window R b) : W.Before 1 :=
  ⟨1,1,Supported.one _,Supported.one _,norm_one.le,norm_one.le,(one_mul _).symm⟩

theorem Before.norm (h : W.Before L) : ‖L‖ ≤ 1 := by
  obtain ⟨P,Q,_,_,h₁,h₂,rfl⟩ := h
  exact contract h₁ h₂

theorem Before.mulAB (h : W.Before L) (hx : Λ.Supported W.AB X) (hn : ‖X‖ ≤ 1) :
    W.Before (L*X) := by
  obtain ⟨P,Q,hp,hq,h₁,h₂,rfl⟩ := h
  refine ⟨P*X,Q,hp.mul hx,hq,contract h₁ hn,h₂,?_⟩
  rw [Matrix.mul_assoc,hq.comm hx (by exact disjoint_compl_right),← Matrix.mul_assoc]

theorem Before.kick (h : W.Before L) (hu : Λ.Gate i U) : W.Before (L*U) := by
  by_cases e : i ∈ W.C
  · obtain ⟨P,Q,hp,hq,h₁,h₂,rfl⟩ := h
    exact ⟨P,Q*U,hp,hq.mul (hu.localOp.mono_singleton e),h₁,contract h₂ hu.norm.le,
      Matrix.mul_assoc _ _ _⟩
  exact h.mulAB (hu.localOp.mono_singleton (Finset.mem_compl.mpr e)) hu.norm.le

theorem Post.one (W : Λ.Window R b) : W.Post 1 := ⟨Supported.one _,norm_one.le⟩
theorem Post.mul (h : W.Post M) (h' : W.Post X) : W.Post (M*X) :=
  ⟨h.1.mul h'.1,contract h.2 h'.2⟩
theorem Post.kick (hu : Λ.Gate i U) (hi : i ∈ W.BC) : W.Post U :=
  ⟨hu.localOp.mono_singleton hi,hu.norm.le⟩
theorem Post.flow (W : Λ.Window R b) (t : ℝ) : W.Post (JointAreaLaws.flow W.T t) :=
  ⟨W.flow_local _ _,norm_flow (W.gen_star _) _⟩

theorem After.nonneg (l : W.After p L) : 0 ≤ p := by
  induction l with
  | start => exact le_rfl
  | run _ _ h ih => exact add_nonneg ih h
  | kick _ _ ih => exact ih

theorem After.norm (l : W.After p L) : ‖L‖ ≤ 1 := by
  induction l with
  | start h => exact h.norm
  | run _ h _ ih => exact contract ih (norm_flow W.K_star _)
  | kick _ hu ih => exact contract ih hu.norm.le

theorem After.circuit {Z : Λ.Region} {n : ℕ} (l : W.After p L) (h : Λ.Circuit Z n X) :
    W.After p (L*X) := by
  induction h generalizing L with
  | one => rwa [Matrix.mul_one]
  | cons _ hu _ ih => rw [← Matrix.mul_assoc]; exact ih (l.kick hu)

/-- The same elapsed time is paid for the whole word, regardless of the
number of inserted local unitaries. -/
theorem After.merge (l : W.After p L) (v : W.Path s V) (m : W.Post M) :
    ∃ L' V' M', W.Before L' ∧ W.Path (s+p) V' ∧ W.Post M' ∧ L*V*M = L'*V'*M' := by
  induction l generalizing s V M with
  | start h => exact ⟨_,_,_,h,by simpa using v,m,rfl⟩
  | @run p L l t ht ih =>
    obtain ⟨L',V',M',hl,hv,hm,he⟩ := ih (v.run t ht) ((Post.flow W t).mul m)
    refine ⟨L',V',M',hl,by rwa [show s+(p+t) = s+t+p by ring],hm,?_⟩
    rw [← he]
    have hc : flow W.T (-t) * flow W.T t = 1 := by
      simpa using flow_cancel (W.gen_star W.BC) (-t)
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (flow W.T (-t)) (flow W.T t),hc,one_mul]
  | @kick p L i Q l hq ih =>
    by_cases e : i ∈ W.A
    · obtain ⟨L',V',M',hl,hv,hm,he⟩ := ih (v.kickA hq e) m
      exact ⟨_,_,_,hl,hv,hm,by rw [Matrix.mul_assoc L Q V,he]⟩
    have hi : i ∈ W.BC := Finset.mem_compl.mpr e
    obtain ⟨L',V',M',hl,hv,hm,he⟩ := ih (v.kickBC hq hi) ((Post.kick hq hi).mul m)
    refine ⟨_,_,_,hl,hv,hm,?_⟩
    rw [← he]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ Q,hq.left_inv,one_mul]

theorem Ordered.start {f : TestFn Λ} (h : W.Ordered f) (hl : W.Before L) (hm : W.Post M) :
    ‖f (L*1*M)‖ ≤ 1 := by
  obtain ⟨P,Q,hp,hq,h₁,h₂,rfl⟩ := hl
  rw [mul_one,Matrix.mul_assoc]
  exact h _ _ hp ((hq.mono W.sub).mul hm.1) h₁ (contract h₂ hm.2)

end JointAreaLaws.Box.Window
