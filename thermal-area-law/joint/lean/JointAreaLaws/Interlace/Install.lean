import JointAreaLaws.Interlace.Interface

/-! Uniform placement with slack in the square. Each array receives a color and certifies all exterior regions up to its chosen lead length. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

variable {m n s l D : ℕ}
variable {w r : ℕ} {C : Color m D}

open Scales
variable {B t K : ℝ}

theorem capacity (H : Parameters m n K t) (hd : (D:ℝ) ≤ K) :
    N m*D*D ≤ n+1 := by
  have he : copies m * D * D ≤ amount n := by
    rw [H.volume,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2).trans (H.pow 2 30 (by decide)))
      (copies_pos _).le
  unfold copies amount at he
  exact_mod_cast he

theorem widen (P : Layers.System w B) (s v : ℕ) (hr : 1 ≤ r)
    (h : s+r ≤ v+1) :
    P.plane.box.cmi P.H.σ (P.plane.box.corner s)
      (univ.filter fun y => v < (y 1).val) ≤ P.info s r := by
  apply Overlap.compare _ hr
  intro x hx y hy
  have ht := (P.plane.box.corner_mem s x).mp hx
  have hu := (mem_filter.mp hy).2
  rw [Box.distance_two];unfold Nat.dist;omega

theorem certificate (W : Frame C n s (4*r) w) (hr : 1 ≤ r)
    (H : Parameters m n K t) (hd : (D:ℝ) ≤ K)
    (hs : 18/K ≤ Decode.perLead (4*r) t) (hb : multiplier laneCount*t ≤ B) :
    ∃ P : Layers.System w B,
      (∀ z,P.size z ≤ Plan.dimension) ∧
      (∀ z,C.index ∉ colors D s z → P.size z = 1) ∧
      ∀ a,1 ≤ a → a ≤ r → t/(4*K^10001) ≤ P.info s a := by
  obtain ⟨G,hG⟩ := Router.information W.wires W.adjacent W.partition W.joined W.extra_out
    (H.ready hb) (admissible C H hd s) rfl hr
  let P : Layers.System w B :=
    ⟨⟨Plan.dimension,W.wires.site.spin,W.wires.site.bound⟩,G⟩
  refine ⟨P,P.size_le,W.inactive,fun a ha ar => ?_⟩
  have hv := H.channel_count.trans ((H.margin r hs).trans hG)
  have ht := widen P s (Color.line D m s m + 4*r) ha (by
    have := Color.line_gt D m s m;omega)
  have he : W.A = P.plane.box.corner s := by unfold Frame.A Box.corner;rfl
  rw [he] at hv
  exact hv.trans ht

def count (B : ℝ) := ⌈4*log (2+B)⌉₊

theorem count_low (B : ℝ) : 4*log (2+B) ≤ count B := Nat.le_ceil _

theorem count_high (hb : limit ≤ B) (r : ℕ) : (count B:ℝ) ≤ threshold B r := by
  have hl := log_floor hb
  have hu := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*log (2+B))
  apply le_trans _ (threshold_ge hl (limit_pos.trans_le hb) _)
  unfold count
  linarith [mul_le_mul_of_nonneg_right overhead_lb.1 (by linarith : 0 ≤ log (2+B))]

theorem count_digits (hb : limit ≤ B) (H : Parameters m n K (B/Scales.factor)) :
    m+1 ≤ count B := by
  have hL := log_floor hb
  have hc := (le_self_pow₀ (copies_one m) (by decide : (2:ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ H.one)).trans H.lower)
  have hx := hc.trans (div_le_self (limit_pos.trans_le hb).le factor_one)
  have hl := log_le_log (copies_pos _) (by linarith : copies m ≤ 2+B)
  rw [copies_eq,log_pow] at hl
  have hv := mul_le_mul_of_nonneg_left log_half (Nat.cast_nonneg (α := ℝ) m)
  have hh : (m:ℝ)+1 ≤ count B := by linarith [count_low B]
  exact_mod_cast hh

theorem near (hb : limit ≤ B) (hr : 1 ≤ r) (hi : (r:ℝ) ≤ Scales.cutoff*B*log B)
    (i : Fin (count B)) :
    ∃ u,∀ w ≥ u,∃ P : Layers.System w B,
      (∀ z,P.size z ≤ Plan.dimension) ∧
      (∀ z,i ∉ colors (count B) (side B) z → P.size z = 1) ∧
      ∀ a,1 ≤ a → a ≤ r →
      planeRate B coefficient exponent power (2*(side B+1)) r ≤ P.info (side B) a := by
  obtain ⟨m,n,K,H,hl,hu⟩ := rounding hb hi
  let C : Color m (count B) := ⟨i,count_digits hb H⟩
  have hd := (count_high hb r).trans hl
  have hh := Scales.fits hb H.spare
  obtain ⟨u,h⟩ := eventual C (4*r) hh ((capacity H hd).trans hh)
  refine ⟨u,fun w hw => ?_⟩
  have hs := signal_ok (log_floor hb) (limit_pos.trans_le hb) hr H.pos hl
  have hf : multiplier laneCount*(B/Scales.factor) ≤ B := (mul_div_cancel₀ B factor_pos.ne').le
  obtain ⟨P,hp,hm,hv⟩ := certificate (h w hw) hr H hd hs hf
  exact ⟨P,hp,hm,fun a ha he => (price_bound hb (sides hb).2 H.pos hu).trans (hv a ha he)⟩


end JointAreaLaws.Interlace
