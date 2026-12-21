import JointAreaLaws.Distill.Serial

/-! Exact encoding into qubits, without padding, extra levels or
projection of the Gibbs state. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

namespace Width
variable {d : ℕ} {Λ : Box 1 d} (W : Width Λ)

def qubits : Box 1 2 := ⟨fun _ => W.total-1,fun _ => 1,fun _ => le_rfl⟩

def locate : W.Bits ≃ W.qubits.Point := W.number.trans
  ((finCongr (Nat.sub_add_cancel W.total_pos).symm).trans
    (piUnique (fun i => Fin (W.qubits.side i+1))).symm)

theorem locate_val (x : W.Bits) : (W.locate x 0).val = W.index x := by
  let e := piUnique (fun i => Fin (W.qubits.side i+1))
  let y := finCongr (Nat.sub_add_cancel W.total_pos).symm (W.number x)
  exact congrArg Fin.val (e.apply_symm_apply y)

def atom (i : Λ.Point) : (Fin (W.bits i) → Fin 2) ≃ Fin (Λ.spin i+1) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,W.card])

def toAtoms : W.qubits.Config ≃ Λ.Config :=
  (Equiv.arrowCongr W.locate.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.piCurry (fun i : Λ.Point => fun _ : Fin (W.bits i) => Fin 2)).trans
      (Equiv.piCongrRight W.atom))

theorem cell_value (v : W.qubits.Config) (i : Λ.Point) :
    W.toAtoms v i = W.atom i (fun j => v (W.locate ⟨i,j⟩)) := rfl

def tiles : Tiling Λ W.qubits Unit where
  addr z := ((),(W.locate.symm z).1)
  view := W.toAtoms.trans (funUnique Unit Λ.Config).symm
  cell x y u i := by
    change W.toAtoms x i = W.toAtoms y i ↔ _
    rw [cell_value,cell_value,(W.atom _).injective.eq_iff]
    constructor
    · intro h z hz
      obtain ⟨⟨j,t⟩,rfl⟩ := W.locate.surjective z
      simp only [symm_apply_apply] at hz
      have he : j=i := congrArg Prod.snd hz
      subst j
      exact congrFun h t
    intro h
    funext j
    exact h (W.locate ⟨i,j⟩) (by simp)

theorem diameter : W.tiles.Range 2 20 := by
  intro x y _ h
  obtain ⟨p,rfl⟩ := W.locate.surjective x
  obtain ⟨q,rfl⟩ := W.locate.surjective y
  simp only [tiles,symm_apply_apply] at h
  rw [Box.distance,Fin.sum_univ_one,locate_val,locate_val]
  exact W.max_dist p q h

theorem region (k : ℕ) :
    W.tiles.allRows (Λ.initial k) = W.qubits.initial (W.start k) := by
  ext z
  obtain ⟨p,rfl⟩ := W.locate.surjective z
  simp only [Tiling.mem_all,tiles,symm_apply_apply,Box.initial,mem_filter,mem_univ,
    true_and,W.locate_val,W.before]

theorem internal {k : ℕ} (h : Λ.boundary (Λ.initial k) = 1) :
    0 < W.start k ∧ W.start k < W.qubits.length := by
  obtain ⟨⟨x,y⟩,he⟩ := card_eq_one.mp h
  have hm := mem_filter.mp (show (x,y) ∈ (univ.filter fun e : Λ.Point × Λ.Point =>
      e.1 ∈ Λ.initial k ∧ e.2 ∉ Λ.initial k ∧ Λ.distance e.1 e.2 = 1) from
    he.symm ▸ mem_singleton_self _)
  have hx : (x 0).val < k := (mem_filter.mp hm.2.1).2
  have hy : k ≤ (y 0).val :=
    le_of_not_gt fun h => hm.2.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
  constructor
  · exact lt_of_le_of_lt (Nat.zero_le _) ((W.before ⟨x,⟨0,W.lo x⟩⟩).mpr hx)
  change W.start k < W.total - 1 + 1
  rw [Nat.sub_add_cancel W.total_pos]
  exact (W.start_mono hy).trans_lt (show W.start (y 0).val < W.total from
    (by simpa only [index,add_zero] using W.lt_total ⟨y,⟨0,W.lo y⟩⟩))

theorem qubit_supply {b r : ℝ} (H : Λ.Local 2 b) (k : ℕ)
    (h : Supply (Λ.onCut (Λ.initial k) H.σ).mat r) :
    Supply (W.qubits.onCut (W.qubits.initial (W.start k))
      (W.tiles.replicate H W.diameter).σ).mat r := by
  have hs := W.tiles.supply H W.diameter _ h
  rw [W.region,Fintype.card_unit,Nat.cast_one,one_mul] at hs
  exact hs

end Width
end JointAreaLaws.Distill
