import JointAreaLaws.Process.Recover
import JointAreaLaws.Train.Stable

/-! A network with history-dependent endpoint operators and a common interior. Multiplication concatenates the two endpoint histories. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B C D X Y T : Type} {k : ℕ} {W : Fin k → Type}

abbrev Table (A B T : Type) := A → B → Op T

def sheet (M : Table A B T) (x y : T) := Matrix.of fun a b => M a b x y

def scale (M : Table A B T) (l : A → ℝ) (r : B → ℝ) : Table A B T :=
  fun a b => ((l a : ℂ) * r b) • M a b

def join [Fintype T] (M : Table A B T) (N : Table C D T) :
    Table (A × C) (B × D) T := fun a b => M a.1 b.1 * N a.2 b.2

structure Family (A B X Y : Type) (W : Fin k → Type) (ι : Type) where
  left : A → ι → Op X
  right : B → ι → Op Y
  mid : (i : Fin k) → ι → ι → Op (W i)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def Family.net (P : Family A B X Y W ι) (a : A) (b : B) : Net X Y W ι :=
  ⟨P.left a,P.right b,P.mid⟩

def Family.fuse (P : Family A B X Y W ι) (Q : Family C D X Y W κ) :
    Family (A × C) (B × D) X Y W (ι × κ) where
  left a s := P.left a.1 s.1 * Q.left a.2 s.2
  right b s := P.right b.1 s.1 * Q.right b.2 s.2
  mid i s t := P.mid i s.1 t.1 * Q.mid i s.2 t.2

def Cost (M : Table A B (Space X Y W)) (x : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (P : Family A B X Y W ι) (u v : ℝ)
    (w : Fin (k+1) → ι → ℝ), 0 ≤ u ∧ 0 ≤ v ∧ u*v*Net.weightCost w ≤ exp x ∧
      ∀ a b,(P.net a b).Control 0 u v w ∧ (P.net a b).eval = M a b

variable {M : Table A B (Space X Y W)} {N : Table C D (Space X Y W)} {x y : ℝ}

theorem Cost.join (h : Cost M x) (g : Cost N y) : Cost (Kernel.join M N) (x+y) := by
  obtain ⟨ι,hi,P,u,v,w,hu,hv,hp,he⟩ := h
  obtain ⟨κ,hj,Q,e,f,t,hd,hf,hq,hg⟩ := g
  refine ⟨ι × κ,inferInstance,P.fuse Q,u*e,v*f,fun i s => w i s.1*t i s.2,
    by positivity,by positivity,?_,?_⟩
  · rw [Net.weightCost_fuse,exp_add]
    apply le_trans _ (mul_le_mul hp hq (mul_nonneg (by positivity) (Net.weightCost_nonneg _))
      (exp_pos _).le)
    exact le_of_eq (by ring)
  intro a b
  obtain ⟨ha,hb⟩ := he a.1 b.1
  obtain ⟨hc,hd⟩ := hg a.2 b.2
  constructor
  · have ht := ha.fuse hc le_rfl le_rfl (by norm_num) hu hv
    rw [zero_add] at ht;exact ht
  · exact (Net.eval_fuse (P.net a.1 b.1) (Q.net a.2 b.2)).trans (congrArg₂ (· * ·) hb hd)

theorem Cost.pull (h : Cost M x) (f : C → A) (g : D → B) :
    Cost (fun a b => M (f a) (g b)) x := by
  obtain ⟨ι,hi,P,u,v,w,hu,hv,hp,he⟩ := h
  exact ⟨ι,hi,⟨P.left ∘ f,P.right ∘ g,P.mid⟩,u,v,w,hu,hv,hp,fun a b => he _ _⟩

theorem Cost.const {P : Op (Space X Y W)} (h : Net.Bound P 0 x) :
    Cost (fun _ : A => fun _ : B => P) x := by
  obtain ⟨ι,hi,Q,u,v,w,hu,hv,hq,rfl,he⟩ := h
  exact ⟨ι,hi,⟨fun _ => Q.left,fun _ => Q.right,Q.mid⟩,u,v,w,hu,hv,he,fun _ _ => ⟨hq,rfl⟩⟩

theorem Cost.ends [∀ i,Nonempty (W i)] {L : A → Op X} {R : B → Op Y}
    (hl : ∀ a,‖L a‖ ≤ 1) (hr : ∀ b,‖R b‖ ≤ 1) :
    Cost (fun a b => word (L a) (R b) (fun _ => 1 : ∀ i,Op (W i))) 0 := by
  refine ⟨Unit,inferInstance,⟨fun a _ => L a,fun b _ => R b,fun _ _ _ => 1⟩,1,1,
    fun _ _ => 1,zero_le_one,zero_le_one,by simp [Net.weightCost],?_⟩
  intro a b
  refine ⟨⟨fun _ _ => zero_le_one,?_,?_,?_⟩,?_⟩
  · intro s;rw [sx_zero,one_mul];exact hl a
  · intro s;rw [sx_zero,one_mul];exact hr b
  · intro i s t;simp [Family.net,opNorm_one]
  · rw [Net.eval,Fintype.sum_unique];rfl

theorem Cost.mul {P : Table A B (Space X Y W)} (h : Cost M x) (g : Cost P y) :
    Cost (fun a b => M a b * P a b) (x+y) :=
  (h.join g).pull (fun a => (a,a)) (fun b => (b,b))


end JointAreaLaws.Kernel
