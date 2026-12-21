import JointAreaLaws.Distill.Bell

/-! Bilateral Hadamards interchange bit and phase errors. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I : Type} [Fintype I] [DecidableEq I]

def raw (v : Str I → ℂ) (x : Str I) := ∑ y,chi x y * v y

theorem raw_symm (v w : Str I → ℂ) : br (raw v) w = br v (raw w) := by
  simp only [br,raw,star_sum,star_mul',chi_star,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [chi_flip i j]; ring

theorem raw_twice (v : Str I → ℂ) : raw (raw v) = (size I:ℂ) • v := by
  funext x
  simp only [raw,mul_sum]
  rw [sum_comm]
  have h (y) : (∑ z,chi x z * (chi z y * v y)) = (if x=y then (size I:ℂ) else 0)*v y := by
    simp only [← mul_assoc,← Finset.sum_mul,← chi_flip y,← chi_add,chi_sum,add_zero_bit]
  simp_rw [h]
  simp

theorem raw_mass (v : Str I → ℂ) : mass (raw v) = size I * mass v := by
  apply Complex.ofReal_injective
  rw [← br_self,raw_symm,raw_twice,br_scale,br_self,Complex.ofReal_mul,Complex.ofReal_natCast]

def walsh (I : Type) [Fintype I] [DecidableEq I] : Instrument (Str I) (Str I) Unit :=
  Instrument.single (fun v => ((√(size I):ℂ)⁻¹) • raw v) (by
    intro v w c
    have ha : raw (v + c • w) = raw v + c • raw w := by
      ext1 x
      simp only [raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    dsimp only
    rw [ha,smul_add,smul_comm _ c]) (by
    intro v
    rw [mass_scale,raw_mass,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sqrt_nonneg _),inv_pow,sq_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity)])

theorem raw_bell (e : Label I) (x y : Str I) :
    raw (fun b => raw (fun a => bell e (a,b)) x) y =
      (size I:ℂ) * (chi e.2 e.1 * bell (e.2,e.1) (x,y)) := by
  simp only [raw,mul_sum]
  rw [sum_comm]
  simp only [bell_entry,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,chi_add']
  have h (i) : chi y i * chi y e.1 * (chi x i * chi e.2 i) =
      chi y e.1 * chi (y+(x+e.2)) i := by simp only [chi_add]; ring
  simp_rw [h,← mul_sum,chi_sum,add_zero_bit]
  split
  · rename_i he
    rw [he,chi_add,chi_flip x e.1]
    ring
  simp

theorem both_bell (e : Label I) :
    (walsh I).both (walsh I) ((),()) (bell e) = chi e.2 e.1 • bell (e.2,e.1) := by
  let c := ((√(size I):ℂ)⁻¹)
  have hh : c*c*(size I:ℂ)=1 := by
    unfold c
    rw [← sq,inv_pow,← Complex.ofReal_pow,sq_sqrt (by positivity),Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  funext z
  obtain ⟨x,y⟩ := z
  change c * raw (fun b => c * raw (fun a => bell e (a,b)) x) y = _
  have h (v : Str I → ℂ) : raw (fun b => c * v b) y = c * raw v y := by
    simp only [raw,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h,raw_bell,← mul_assoc,← mul_assoc,hh,one_mul]
  rfl

theorem Corrects.flip {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    {g : Label I → Prop} (hc : Corrects O g) :
    Corrects O (fun e => g (e.2,e.1)) := by
  obtain ⟨f,hf,h⟩ := hc
  refine ⟨_,hf.transform (walsh I) (walsh I),?_⟩
  intro e he
  rw [both_bell]
  exact hf.scaled _ _ (h _ he)

end JointAreaLaws.Distill
