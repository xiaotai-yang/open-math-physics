import JointAreaLaws.Wire.Tensor

/-! How much of the ambient energy can change when a new wire is
attached? Only terms meeting one of its controls have to be paid. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Lower
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Control.lift (A : Control X) (f : Op X →⋆ₐ[ℂ] Op Y) : Control Y where
  op := f A.op
  adj := by rw [← embed_star,A.adj]
  sq := by rw [← map_mul,A.sq,map_one]

namespace Ends
variable (F : Ends X)

def lift (f : Op X →⋆ₐ[ℂ] Op Y) : Ends Y where
  A := F.A.lift f
  B := F.B.lift f
  commute := F.commute.map f

theorem target_lift (f : Op X →⋆ₐ[ℂ] Op Y) (w : ℝ) :
    (F.lift f).target w = f (F.target w) := by rw [target,target,map_smul,map_mul];rfl

theorem target_adj (w : ℝ) : (F.target w).IsHermitian := by
  rw [IsHermitian,target,conjTranspose_smul,conjTranspose_mul,Control.adj,Control.adj,
    F.commute.eq,Complex.star_def,Complex.conj_ofReal]

def Clear (M : Op X) := Commute M F.A.op ∧ Commute M F.B.op

def Near (M : Op X) (r : ℝ) := ∃ U,F.Clear U ∧ ‖M-U‖ ≤ r

variable {F} {M N : Op X} {r s : ℝ}

theorem Clear.add (h : F.Clear M) (g : F.Clear N) : F.Clear (M+N) :=
  ⟨h.1.add_left g.1,h.2.add_left g.2⟩
theorem Clear.smul (h : F.Clear M) (a : ℂ) : F.Clear (a • M) :=
  ⟨h.1.smul_left _,h.2.smul_left _⟩
theorem Clear.lift (h : F.Clear M) (f : Op X →⋆ₐ[ℂ] Op Y) : (F.lift f).Clear (f M) :=
  ⟨h.1.map f,h.2.map f⟩

theorem Clear.kron (h : F.Clear M) (N : Op Y) :
    (F.lift (leftOp X Y)).Clear (M ⊗ₖ N) := by
  have ht (A : Op X) (ha : Commute M A) : Commute (M ⊗ₖ N) (A ⊗ₖ (1:Op Y)) := by
    rw [Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,ha.eq,one_mul,mul_one]
  exact ⟨ht _ h.1,ht _ h.2⟩

theorem Clear.near (h : F.Clear M) : F.Near M 0 := ⟨M,h,by simp⟩

theorem near_norm (F : Ends X) (h : ‖M‖ ≤ r) : F.Near M r :=
  ⟨0,⟨Commute.zero_left _,Commute.zero_left _⟩,by rwa [sub_zero]⟩

theorem Near.mono (h : F.Near M r) (hrs : r ≤ s) : F.Near M s :=
  let ⟨U,g,k⟩ := h; ⟨U,g,k.trans hrs⟩

theorem Near.add (h : F.Near M r) (g : F.Near N s) : F.Near (M+N) (r+s) := by
  obtain ⟨U,hU,hr⟩ := h
  obtain ⟨V,hV,hs⟩ := g
  refine ⟨U+V,hU.add hV,?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hr hs)

theorem Near.smul (h : F.Near M r) (t : ℝ) (ht : 0 ≤ t) : F.Near ((t:ℂ) • M) (t*r) := by
  obtain ⟨U,hU,hr⟩ := h
  refine ⟨(t:ℂ) • U,hU.smul _,?_⟩
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hr ht

theorem Near.lift (h : F.Near M r) (f : Op X →⋆ₐ[ℂ] Op Y) : (F.lift f).Near (f M) r := by
  obtain ⟨U,hU,hr⟩ := h
  exact ⟨f U,hU.lift _,by rw [← map_sub];exact (embed_norm _ _).trans hr⟩

theorem near_sum {I : Type} (S : Finset I) (P : I → Op X) (f : I → ℝ)
    (h : ∀ i ∈ S,F.Near (P i) (f i)) : F.Near (∑ i ∈ S,P i) (∑ i ∈ S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact F.near_norm norm_zero.le
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem clear_target (F : Ends X) (w : ℝ) : F.Clear (F.target w) :=
  (show F.Clear (F.A.op*F.B.op) from
    ⟨(Commute.refl _).mul_left F.commute.symm,F.commute.mul_left (Commute.refl _)⟩).smul _

theorem Near.subtract (h : F.Near M r) (g : F.Clear N) : F.Near (M-N) r := by
  have he := h.add (g.smul (-1)).near
  rwa [neg_one_smul,← sub_eq_add_neg,add_zero] at he

variable {n : ℕ} (G : Line n) {w ε : ℝ}

theorem Near.cost (h : F.Near M r) (he : Line.error n w ≤ ε) (v : X → ℂ) :
    form ((F.J G w)ᴴ * (M ⊗ₖ (1:Op (PathBits n))) * F.J G w) v ≤
      form M v + 48*ε^2*r*mass v := by
  obtain ⟨U,hU,hr⟩ := h
  have hh := (F.change_bound G he (M-U)).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))
  have hk : (M-U) ⊗ₖ (1:Op (PathBits n)) = M ⊗ₖ 1 - U ⊗ₖ 1 := map_sub (leftOp _ _) M U
  rw [hk,Matrix.mul_sub,Matrix.sub_mul,F.untouched G w hU.1 hU.2,sub_sub_sub_cancel_right] at hh
  have hf := (le_abs_self _).trans ((form_abs _ v).trans
    (mul_le_mul_of_nonneg_right hh (by unfold mass;positivity)))
  rw [form_sub] at hf
  linarith

end Ends
end JointAreaLaws.Wire
