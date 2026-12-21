import JointAreaLaws.Device.Visible

/-! Arrange a memory, a bank of outgoing leads, and auxiliary wires.
Measuring the part of the memory in the square gives exactly the
previously defined decoded state. -/
noncomputable section
namespace JointAreaLaws.Device.Cut
open Matrix Gibbs Real Finset Equiv CkgGap Clock Tree Plane
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

variable {R A B : Type} {m n : ℕ} (P : Cut R m n A B)

def scatter (Y W : Type) : (A × Y) × (B × W) ≃ (Raw R m n × Y) × W where
  toFun z := ((P.place (z.1.1,z.2.1),z.1.2),z.2.2)
  invFun z := (((P.place.symm z.1.1).1,z.1.2),(P.place.symm z.1.1).2,z.2)
  left_inv z := by simp
  right_inv z := by simp

def assemble (Y Z W : Type) :
    ((A × Y × (B × W)) × Z) ≃ (Raw R m n × (Y × Z)) × W :=
  (Decode.physical A Y Z (B × W)).trans (P.scatter _ _)

variable {Y W : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    [Nonempty B] (ρ : State ((Raw R m n × Y) × W))

def state := ρ.relabel (P.scatter Y W)

theorem read_eq :
    (Decode.read P.label (left (P.state ρ))).mat = (Device.requested (left ρ)).mat := by
  ext ⟨q,i⟩ ⟨q',j⟩
  rw [Decode.read_entry,Device.requested,Decode.read_entry,
    ← (P.place.trans (encode R m n).symm).sum_comp,Fintype.sum_prod_type]
  simp only [state,left_mat,decoded,State.relabel_mat,submatrix_apply,Fields.onBook,matPtrace2,
    Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply,
    Equiv.apply_symm_apply,scatter,coe_fn_mk,ite_sum_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [P.visible_eq a b, readRaw]

omit [Nonempty B] in
theorem buffer_left :
    (left (right (P.state ρ))).mat = (right ((left (left ρ)).relabel P.place)).mat := by
  simp only [left_mat,right_mat,state,State.relabel_mat]
  ext i j
  simp only [matPtrace1,matPtrace2,submatrix_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Nonempty B] in
theorem buffer_right : (right (right (P.state ρ))).mat = (right ρ).mat := by
  simp only [right_mat,state,State.relabel_mat]
  ext i j
  simp only [matPtrace1,submatrix_apply]
  conv_rhs => rw [Fintype.sum_prod_type,← P.place.sum_comp,Fintype.sum_prod_type]
  conv_lhs => enter [2,b];rw [Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem buffer_bound [Nonempty A] [Nonempty W] (h : ℝ) :
    S (right (P.state ρ)) ≤ billOut h (left ρ) + tax R m n h + S (right ρ) := by
  have ht := subadditivity (right (P.state ρ))
  rw [S_congr (P.buffer_left ρ),S_congr (P.buffer_right ρ)] at ht
  exact ht.trans (add_le_add_left (P.exterior (left (left ρ)) h) _)

variable [Nonempty W] [Nonempty A] {t q h b T s : ℝ} {k l : ℕ}

theorem decoded_bound (ρ : State ((Raw R m n × Decode.Leads (Address R m) l) × W))
    (hp : ρ.Faithful) (H : Scale m n q b h T s)
    (L : Fields R (Decode.Leads (Address R m) l) m)
    (hL : (Decode.ideal (Address R m) l t).mat = Decode.block L.aim) :
    (Decode.read P.label (left (P.state ρ))).entropy (Decode.ideal (Address R m) l t).gibbs +
      S (right (P.state ρ)) ≤
    (left ρ).entropy (L.virtual H.small n h T).gibbs + S (right ρ) +
      error R m n q b h s + tax R m n h := by
  rw [State.entropy_congr (P.read_eq ρ) (rfl : (Decode.ideal (Address R m) l t).gibbs.mat =
    (Decode.ideal (Address R m) l t).gibbs.mat)]
  linarith [free_gap H L _ hL (left ρ) (Plane.faithful_left hp),P.buffer_bound ρ h]

theorem device_information (ρ : State ((Raw R m n × Decode.Leads (Address R m) l) × W))
    (hp : ρ.Faithful) (H : Scale m n q b h T s) (hl : l = 4*k)
    (ht : 0 < t) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (L : Fields R (Decode.Leads (Address R m) l) m)
    (hL : (Decode.ideal (Address R m) l t).mat = Decode.block L.aim)
    {δ : ℝ} (hw : (left ρ).entropy (L.virtual H.small n h T).gibbs + S (right ρ) ≤ δ) :
    (Fintype.card (Address R m):ℝ) * (Decode.perLead l t - 16*a) -
      4*(δ+error R m n q b h s+tax R m n h)/a^4 ≤
    conditional (ρ.relabel (P.assemble _ _ _)) := by
  have he := (P.decoded_bound ρ hp H L hL).trans
    (add_le_add_left (add_le_add_left hw _) _)
  have h₁ := Decode.device_bound P.label (P.onto H.large.le) (P.state ρ)
    (fun _ => hp _) hl ht ha ha' he
  let hc := (Decode.physical A (Address R m → Mid l) (Address R m → Bool) (B × W))
  have hm : ((P.state ρ).relabel hc).mat = (ρ.relabel (P.assemble _ _ _)).mat := by
    simp only [state,State.relabel_mat,submatrix_submatrix];rfl
  have hsub {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
      {σ τ : State ((X × Y) × Z)} (hσ : σ.mat = τ.mat) : conditional σ = conditional τ := by
    have hh : (left σ).mat = (left τ).mat := by rw [left_mat,hσ,left_mat]
    have hb : (right (left σ)).mat = (right (left τ)).mat := by rw [right_mat,hh,right_mat]
    have hg : (right (orient σ)).mat = (right (orient τ)).mat := by
      simp only [right_mat,orient,State.relabel_mat,hσ]
    rw [conditional,conditional,S_congr hh,S_congr hb,S_congr hg,S_congr hσ]
  exact h₁.trans_eq (hsub hm)

end JointAreaLaws.Device.Cut
