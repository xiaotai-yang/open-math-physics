import ThermalSeparability.Signals.Bilateral

/-! The unprocessed center is retained throughout the iteration. Only
the loss of information outside the center enters the estimate. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

open Recovery
variable {A B E D : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq D]

variable {ε H q : ℝ} {e : (A × E) × (B × D) ≃ X}
  [Nonempty A] [Nonempty B] [Nonempty D] [Nonempty E]

theorem center_approx (hl : Iso L) (hr : Iso R) (l : LeftLocal e L) (r : RightLocal e R)
    (hi : mutualInfo (ρ.relabel e) - mutualInfo (middle (ρ.relabel e)) ≤ H)
    (hm : trNorm (ρ.mat-memory ρ (lr L R)) ≤ ε)
    (n : ℕ) (hn : 0 < n) :
    PPTApprox (labelState ρ (hl.lr hr)) (n*ε + infoConstant*(H/n)^(1/3 : ℝ)) := by
  choose M hM using l
  choose N hN using r
  let a := (fstOp (A × E) (B × D)).comp (fstOp A E)
  let b := (sndOp (A × E) (B × D)).comp (fstOp B D)
  have ia : Function.Injective a := fun _ _ eq =>
    fst_inj (E:=E) (fst_inj (A:=A × E) (E:=B × D) eq)
  have ib : Function.Injective b := fun _ _ eq =>
    fst_inj (E:=D) (snd_inj (E:=A × E) (A:=B × D) eq)
  have hv := local_iso e a ia hl hM
  have hw := local_iso e b ib hr hN
  let P : Emitters A B I J := ⟨col M,col N,hv,hw⟩
  let S := ρ.relabel e
  let T := P.withCenter E D
  have k := execute S hv hw P rfl rfl (map_iso e (hl.lr hr)) (by
    intro p
    rw [lr,map_mul,hM,hN,fst_snd])
  have ch : (T.out S).mat = (labelState ρ (hl.lr hr)).mat := by
    rw [Emitters.out,left_mat]
    change matPtrace2 (regroup ((P.withCenter E D).apply S)).mat = _
    rw [k,←left_mat]
    exact label_local ρ e _
  have cm : (T.next S).mat = (memory ρ (lr L R)).submatrix e e := by
    rw [Emitters.next,right_mat]
    change matPtrace1 (regroup ((P.withCenter E D).apply S)).mat = _
    rw [k,←right_mat]
    exact memory_local ρ e (hl.lr hr)
  have h₁ : dist₁ S (T.next S) ≤ ε := by
    rw [dist₁,cm]
    change trNorm ((ρ.relabel e).mat - _) ≤ _
    rw [State.relabel_mat]
    have h := sx_relabel 1 (ρ.mat-memory ρ (lr L R)) e
    rw [sx_one,sx_one] at h
    exact h.trans_le hm
  have h₂ : dist₁ (labelState ρ (hl.lr hr)) (T.out S) ≤ ε := by
    rw [dist₁,ch,sub_self,(trNorm_eq_zero_iff _).mpr rfl]
    exact (trNorm_nonneg _).trans hm
  exact P.center_test S _ n hn hi h₁ h₂

def pptCost := 12+infoConstant

theorem count_scale (hq : 0 < q) (hs : q ≤ 1) :
    0 < ⌈(q^3)⁻¹⌉₊ ∧ (⌈(q^3)⁻¹⌉₊:ℝ)*q^3 ≤ 2 ∧ 1 ≤ (⌈(q^3)⁻¹⌉₊:ℝ)*q^3 := by
  have ha := Nat.ceil_lt_add_one (show 0 ≤ (q^3)⁻¹ by positivity)
  have hc := Nat.le_ceil ((q^3)⁻¹)
  have hb := mul_lt_mul_of_pos_right ha (pow_pos hq 3)
  have hd := mul_le_mul_of_nonneg_right hc (pow_pos hq 3).le
  rw [add_mul,inv_mul_cancel₀ (by positivity : q^3 ≠ 0),one_mul] at hb
  rw [inv_mul_cancel₀ (by positivity : q^3 ≠ 0)] at hd
  exact ⟨Nat.ceil_pos.mpr (by positivity),by linarith [pow_le_one₀ hq.le hs (n:=3)],hd⟩

theorem scaled_approx (hl : Iso L) (hr : Iso R) (l : LeftLocal e L) (r : RightLocal e R)
    (hi : mutualInfo (ρ.relabel e) - mutualInfo (middle (ρ.relabel e)) ≤ H)
    (hm : trNorm (ρ.mat-memory ρ (lr L R)) ≤ 6*H*q^4)
    (hq : 0 < q) (hs : q ≤ 1) (hh : 1 ≤ H) :
    PPTApprox (labelState ρ (hl.lr hr)) (pptCost*H*q) := by
  obtain ⟨hn,hu,hv⟩ := count_scale hq hs
  have hp : 0 < (⌈(q^3)⁻¹⌉₊:ℝ) := by exact_mod_cast hn
  have hx : 0 < H := zero_lt_one.trans_le hh
  apply (center_approx hl hr l r hi hm _ hn).mono
  have he : (H/⌈(q^3)⁻¹⌉₊)^(1/3:ℝ) ≤ H*q := by
    have d : H/(⌈(q^3)⁻¹⌉₊:ℝ) ≤ (H*q)^3 := by
      rw [div_le_iff₀ hp,mul_pow]
      exact ((le_self_pow₀ hh (by decide : (3:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) hv)).trans_eq (by ring)
    apply (rpow_le_rpow (by positivity) d (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
    rw [show (1/3:ℝ) = (↑(3:ℕ):ℝ)⁻¹ by norm_num,pow_rpow_inv_natCast (by positivity) (by decide)]
  unfold pptCost
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ H*q by positivity),
    mul_le_mul_of_nonneg_left he infoConstant_pos.le]

end ThermalSeparability.Columns
