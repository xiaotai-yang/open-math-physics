import Magnets.Lee.Trace

/-! # Real matrices in the closed Lee–Yang class -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M N : Op κ}

def Plain (M : Op κ) : Prop := ∀ i j, conj (M i j) = M i j

omit [Fintype κ] in
lemma Plain.one : Plain (1:Op κ) := by
  intro i j
  simp [Matrix.one_apply]

omit [DecidableEq κ] [Fintype κ] in
lemma Plain.add (h : Plain M) (k : Plain N) : Plain (M+N) := by
  intro i j
  simp only [Matrix.add_apply,map_add,h _ _,k _ _]

omit [DecidableEq κ] [Fintype κ] in
lemma Plain.sub (h : Plain M) (k : Plain N) : Plain (M-N) := by
  intro i j
  simp only [Matrix.sub_apply,map_sub,h _ _,k _ _]

omit [DecidableEq κ] [Fintype κ] in
lemma Plain.scale (h : Plain M) (t : ℝ) : Plain ((t:ℂ) • M) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,h _ _]

omit [DecidableEq κ] in
lemma Plain.mul (h : Plain M) (k : Plain N) : Plain (M*N) := by
  intro i j
  simp only [Matrix.mul_apply,map_sum,map_mul,h _ _,k _ _]

omit [DecidableEq κ] in
lemma Plain.tr (h : Plain M) : conj (trace M) = trace M := by
  simp only [trace,diag_apply,map_sum,h _ _]

omit [DecidableEq κ] in
lemma Plain.imag (h : Plain M) : (trace M).im = 0 := Complex.conj_eq_iff_im.mp h.tr

omit [DecidableEq κ] in
lemma Plain.cast (h : Plain M) : ((trace M).re:ℂ) = trace M := Complex.conj_eq_iff_re.mp h.tr

omit [DecidableEq κ] [Fintype κ] in
lemma Plain.isClosed : IsClosed {M : Op κ | Plain M} := by
  simp only [Plain,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)

end

lemma Plain.site {Y : Op Bool} (h : Plain Y) (x : Λ) : Plain (atSite x Y) := by
  classical
  intro i j
  rw [atSite_apply]
  split <;> simp [h _ _]

lemma Direction.plain (p : Direction) (t : ℝ) : Plain (p.mark t) := by
  intro i j
  cases i <;> cases j <;> simp [mark,perp,rot,vec,vecMulVec_apply]

lemma plain_insert (s : ι → ℝ) (x : Λ) (p : Direction) : Plain (insert s x p) :=
  (p.plain _).site x

structure Network (s : ι → ℝ) (A : Op (Bits Λ)) : Prop where
  signs : Signs s
  closed : Closed s A
  real : Plain A

lemma Network.mul (h : Network s A) (k : Network s B) : Network s (A*B) :=
  ⟨h.signs,h.closed.mul k.closed h.signs,h.real.mul k.real⟩

lemma Network.one (g : Signs s) : Network (Λ:=Λ) s 1 := ⟨g,Closed.one _,Plain.one⟩

lemma Network.pow (h : Network s A) (n : ℕ) : Network s (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact one h.signs
  | succ n ih => rw [pow_succ];exact ih.mul h

lemma Network.isClosed (s : ι → ℝ) : IsClosed {A : Op (Bits Λ) | Network s A} := by
  by_cases h : Signs s
  · have e : {A : Op (Bits Λ) | Network s A} = {A | Closed s A} ∩ {A | Plain A} :=
      Set.ext fun _ => ⟨fun p => ⟨p.closed,p.real⟩,fun p => ⟨h,p.1,p.2⟩⟩
    rw [e];exact (Closed.isClosed s).inter Plain.isClosed
  have e : {A : Op (Bits Λ) | Network s A} = ∅ := Set.eq_empty_of_forall_notMem (fun _ p => h p.signs)
  rw [e]
  exact isClosed_empty

end Magnets.Lee
