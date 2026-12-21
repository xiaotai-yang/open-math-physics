import JointAreaLaws.Walk.Sweep

/-! Instantiating the pressure oracle for every admissible strong-temperature interval and every possible coordinate trial. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Engine Shadow Conditioning Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X : I → Type} {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
namespace Board
variable {S : Board C L A X B}

structure Strong (S : Board C L A X B) : Prop where
  one : ∀ i,1 ≤ S.b i
  mix : ∀ i,S.b i*(S.a i).p ≤ ((S.a i).u:ℝ)^3
  temp : Acc (working S.hc) (fun j => S.b j.1)

theorem half (S : Board C L A X B) (i : I) :
    (S.a i).Window (S.b i) (1/2) := by
  refine ⟨S.pos i,S.cold i,?_,by norm_num,by norm_num⟩
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (S.a i).u_base 2
  have hn : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (S.pos i) hn).trans ((S.cold i).trans ht)

theorem Strong.range (h : S.Strong) : S.pool.Range true (Fold.HalfTime I) :=
  ⟨S.half,(Near.rat _ (1/2)).congr (by intro;norm_num [Fold.HalfTime]),h.one⟩

theorem Strong.disk (h : S.Strong) :
    Acc (working S.hc) (fun j => (S.a j.1).disk (S.b j.1)) := by
  have hv := S.pool.base.u.real
  have ht := h.temp.inv_of_lower zero_lt_one (fun _ => h.one _)
  apply ((Acc.one _).neg.max (hv.mul ht).neg).neg.congr
  intro j
  change -max (-1) (-((S.a j.1).u*(S.b j.1)⁻¹:ℝ)) = _
  rw [Plan.disk,div_eq_mul_inv,max_def,min_def]
  split <;> split <;> linarith

theorem Strong.accept (h : S.Strong) (i : I) :
    (S.a i).Accept ((S.a i).disk (S.b i)) (1/2) := by
  have hb : 0 < S.b i := zero_lt_one.trans_le (h.one _)
  exact (S.a i).fast_grid hb (S.cold i) (h.mix i) (by norm_num)
    ((by norm_num : ‖(1/2:ℂ)‖ ≤ 1000).trans (S.a i).largeR)

theorem direct_index (S : Board C L A X B) : S.sc.direct.index (fun _ => (0,0)) :=
  Shape.index.pair (S := S.sc.dim.indices) (T := S.sc.dim.indices)
    (Calc.const _ (0:ℕ)) (Calc.const _ (0:ℕ))

theorem filtered_index (S : Board C L A X B) : S.sc.filtered.index (fun _ => (0,0,0)) :=
  Shape.index.pair (S := S.sc.nodes) (T := S.sc.direct) (Calc.const _ (0:ℕ)) S.direct_index

theorem Strong.evaluator (h : S.Strong) (hg : S.Readable) : ∃ W,S.Reader W := by
  have he (i) := (S.a i).disk_size (zero_lt_one.trans_le (h.one i))
  obtain ⟨Q,hq⟩ := (S.pool_ok hg).filtered h.range (r := fun i => (S.a i).disk (S.b i))
    h.disk h.accept he
  obtain ⟨R,W,hR,hw⟩ := hq.queries (S.pool_ok hg) h.range
    (j := fun _ => (0,0,0)) S.filtered_index
  have hs := Pool.sound_filtered (P := S.pool) h.range h.accept he hR
  exact ⟨W,⟨_,R,hs,hw⟩⟩
end Board


end JointAreaLaws.Walk
