import JointAreaLaws.Wiring.Device

/-! Connecting the computed parameters to both algorithms. In the longer-time regime the grid radius is u divided by the rounded inverse temperature. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

open Output
theorem rational_bound (q : ℚ) : |(q:ℝ)| ≤ q.num.natAbs := by
  rw [Rat.cast_def,abs_div,abs_of_pos (show (0:ℝ) < q.den by exact_mod_cast q.den_pos)]
  have hu : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  exact (div_le_self (abs_nonneg _) hu).trans (by simp)

theorem moderate_rat {z : I → ℚ} {r : I → ℕ} (h : Size r z) :
    Moderate r fun i => |(z i:ℝ)| := by
  apply (Moderate.power h.num.abs.nat).mono
  intro i
  apply (rational_bound _).trans
  exact_mod_cast (Nat.size_le.mp (le_refl (z i).num.natAbs.size)).le

namespace Setup
variable (h : Setup C T f) (hm : Packing.Suitable M d R t)
include h

theorem strong (hc : ∀ i,(1:ℝ) ≤ (f i).B) : (h.board hm).Strong := by
  refine ⟨hc,?_,Acc.exactRat ((Engine.zero h.known).ext.lift h.B)
    ((moderate_rat h.B.size).pull Prod.fst)⟩
  intro i
  cases hf : M.fast
  · have ht : ((f i).p:ℝ) ≤ (f i).u := by exact_mod_cast ((f i).long hf).1
    change (↑(f i).B:ℝ) * (f i).p ≤ ((f i).u:ℝ)^3
    rw [pow_succ]
    exact mul_le_mul (f i).cold ht (by positivity) (sq_nonneg _)
  exact ((f i).bounded hf).1

include hm in
theorem radius (hc : ∀ i,(1:ℝ) ≤ (f i).B) :
    Acc (working h.known) fun j => (f j.1).radius := by
  have hs := h.strong hm hc
  cases hf : M.fast
  · have ht := (h.board hm).pool.base.u.real
    apply (ht.mul (hs.temp.inv_of_lower zero_lt_one (fun _ => hc _))).congr
    intro j
    change ((f j.1).u:ℝ) * ((f j.1).B:ℝ)⁻¹ = _
    simp [Job.radius,hf,div_eq_mul_inv]
  exact hs.disk.congr fun _ => by simp [Job.radius,hf,board]

theorem direct_ready (hw : ∀ i,((f i).B:ℝ) ≤ 1) :
    (h.direct hm).Ready false (h.board hm).sc.direct (fun _ => (0,0)) := by
  refine ⟨(h.layout hm).heat hw,?_⟩
  intro z hz hn
  apply Output.direct (P := (h.board hm).bare) ((h.board hm).bare_ok (h.readable hm))
  exact ⟨fun i => (hz i).window,hn,fun i => (hz i).for_weak (hw i),fun _ _ => rfl⟩

theorem optimized_ready (hc : ∀ i,(1:ℝ) ≤ (f i).B) :
    ∃ v,(h.optimized hm v).Ready true (h.board hm).sc.filtered (fun _ => (0,0,0)) := by
  obtain ⟨v,hv⟩ := (h.layout hm).cool (h.strong hm hc)
  refine ⟨v,hv,?_⟩
  intro z hz hn
  exact sampled (P := (h.board hm).pool) ((h.board hm).pool_ok (h.readable hm))
    ⟨fun i => (hz i).window,hn,hc⟩ (r := fun i => (f i).radius) (h.radius hm hc)
    (fun i => ((hz i).sample (hc i)).1) (fun i => ((hz i).sample (hc i)).2)

include hm in
theorem select (hr : (∀ i,((f i).B:ℝ) ≤ 1) ∨ (∀ i,(1:ℝ) ≤ (f i).B)) {W : Prop}
    (go : ∀ (X : I → Type) (B : Type) [Format B] (K : I → Type)
      [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)] (U : Device C T f X B)
      (s : Bool) (V : Shadow.Shape (Engine.zero U.setup.known) K) (j : ∀ i,K i),
      U.Ready s V j → W) : W := by
  rcases hr with hw|hc
  · exact go _ _ _ (h.direct hm) _ _ _ (h.direct_ready hm hw)
  obtain ⟨v,hv⟩ := h.optimized_ready hm hc
  exact go _ _ _ (h.optimized hm v) _ _ _ hv
end Setup


end JointAreaLaws.Wiring
