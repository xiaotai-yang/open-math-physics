import JointAreaLaws.Interlace.Lanes

/-! Spacing the arrays increases each path length by at most a quadratic factor in the common number of colors. The thermal scale inequalities have room for this factor. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
namespace Color
variable (C : Color m D)

theorem rise_cost (n s : ℕ) (e : Trace m) :
    layer m (depthAt e) ≤ (C.path n s e).d1 := by
  have he := row_gt m s (depthAt e)
  have ht := he.trans (cross_lo s e)
  rw [Route.d1,start,show (C.path n s e).height=C.high s e from rfl,
    high,line,spread,spread,if_neg ht.not_ge,if_neg he.not_ge,crossY]
  rw [show row m s (depthAt e)+layer m (depthAt e)+laneId e-(s+1) =
      row m s (depthAt e)-(s+1)+layer m (depthAt e)+laneId e by omega,add_mul,add_mul]
  have := Nat.le_mul_of_pos_right (layer m (depthAt e)) C.pos
  omega

theorem path_upper (n s : ℕ) (e : Trace m) :
    C.travel n s e + 1 ≤ 4*(band m (depthAt e) * D * D) := by
  let W := C.path n s e
  let p := band m (depthAt e)*D
  have hl : line D m s (depthAt e) < W.height := C.high_lo _ _
  have hu : W.height < line D m s (depthAt e)+p := (C.high_hi _ _).trans_eq (line_succ ..)
  have hv : p ≤ p*D := Nat.le_mul_of_pos_right _ C.pos
  have ha : W.d1 ≤ p := by rw [Route.d1,show W.a.2 = _ from C.start n s e];omega
  have hb : W.d2 ≤ p*D := by
    have ht : W.a.1 < p*D := C.column_bound (begin_x n s e)
    have he : W.b.1 < p*D := C.column_bound (end_x n s e)
    unfold Route.d2 Nat.dist;omega
  have hc : W.d3 ≤ p := by
    rw [Route.d3,show W.b.2 = _ from C.finish n s e,line_succ]
    unfold Nat.dist;split <;> omega
  change W.d1+W.d2+W.d3+1 ≤ 4*(p*D)
  omega

theorem product (n s : ℕ) (e : Trace m) :
    N m * amount n ≤ ((C.travel n s e:ℝ)+1) * traffic n e.1 ∧
    ((C.travel n s e:ℝ)+1) * traffic n e.1 ≤
      4*scaleX m*D*D*(N m*amount n) := by
  have ht := (traffic_pos n e).le
  rw [← product_exact n e]
  constructor
  · apply mul_le_mul_of_nonneg_right _ ht
    have hv := C.rise_cost n s e
    unfold travel Route.n
    exact_mod_cast (show layer m (depthAt e) ≤ (C.path n s e).n + 1 by unfold Route.n;omega)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  have hh := C.path_upper n s e
  rw [band,show 4*(scaleX m*layer m (depthAt e)*D*D)=4*scaleX m*D*D*layer m (depthAt e)
    by ring] at hh
  exact_mod_cast hh
end Color

open Scales
variable {t K : ℝ} (C : Color m D) (H : Parameters m n K t)
include H

theorem load (hd : (D:ℝ) ≤ K) (s : ℕ) (e : Trace m) :
    Load m K (traffic n e.1) (C.travel n s e) := by
  have hk := H.pos
  have hc := copies_pos m
  have hh := C.product n s e
  rw [H.volume,← copies] at hh
  have hn : 1 ≤ K^30 := one_le_pow₀ H.one
  constructor
  · exact (H.load s e).one
  · apply le_trans _ hh.1
    rw [pairCount,pow_two,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hn
  apply hh.2.trans
  calc
    _ ≤ K*K^3*K*K*(copies m*(copies m*K^30)) := by
      gcongr <;> first | linarith [H.big] | exact H.band_scale
    _ = pairCount m*K^36 := by rw [pairCount];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.pow _ _ (by decide)) (count_pos m).le

theorem admissible (hd : (D:ℝ) ≤ K) (s : ℕ) (e : Trace m) :
    Cells.Board.admissible t (reserve K) (activity K) (thermal K) (C.travel n s e)
      (Floor.mulRate m (clock K) * traffic n e.1) (traffic n e.1) :=
  let h := load C H hd s e
  ⟨fun _ hv => ⟨H.tuning h hv,H.active h hv⟩,H.pressure h⟩


end JointAreaLaws.Interlace
