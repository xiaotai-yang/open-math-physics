import ThermalSeparability.Canonical.Scale

/-! Applying the analytic comparison at the two selected prefixes.
The short light cone ends at the second prefix. The long one ends at
the actual complement of C, which need not coincide with a level set. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

variable {x T K B : ℝ} {i j : ℕ} (H : Λ.Local R b)

theorem early_room (s : Scale D d R l p b x T) : 1 ≤ l/8 := by
  have h := s.many
  have r := s.range
  omega

theorem short_window (s : Scale D d R l p b x T)
    (ha : A.Nonempty) (hc : C.Nonempty)
    (hi : l/3 ≤ i) (e : i < j) (hj : j ≤ l/2) (hd : l ≤ 16*⌈x^4⌉₊*(j-i)) :
    FlowOn (Λ.onCut A H.σ) ((P.buffers i).add (Λ.Basis A))
      ((P.buffers j).add (Λ.Basis A)) (restricted H A (P.front j)ᶜ)
      (widthAt x^2) (smallRate x T) := by
  obtain ⟨r,hg,hr⟩ := gap_front (i:=i) (j:=j) P ha hc (by omega)
  have hy : (l:ℝ) ≤ 32*x^4*r := by
    have hy : (l:ℝ) ≤ 16*⌈x^4⌉₊*(r:ℝ) := by exact_mod_cast hd.trans (Nat.mul_le_mul_left _ hr)
    linarith only [hy,mul_le_mul_of_nonneg_right s.bands_room.2 (Nat.cast_nonneg r)]
  have h₀ := early_room s
  have ht := s.time
  exact to_flow P H s.range s.temp_pos (by omega) (by omega) _ hg (s.past hy)
    (by unfold smallRate; positivity) (s.speed_short hy) (s.decay hy)

theorem long_window (s : Scale D d R l p b x T)
    (ha : A.Nonempty) (hc : C.Nonempty) (dis : Disjoint A C)
    (hi : l/3 ≤ i) (hj : i ≤ l/2) :
    FlowOn (Λ.onCut A H.σ) ((P.buffers i).add (Λ.Basis A))
      ((frame dis).add (Λ.Basis A)) (restricted H A C)
      T (smallRate x T) := by
  obtain ⟨r,hg,hr⟩ := gap_end (i:=i) P ha hc
  have hy : l ≤ 2*r := by omega
  have hs : (l:ℝ) ≤ 32*x^4*r := by
    have h : (l:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hy
    linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ s.x1 (n:=4)) (Nat.cast_nonneg r),
      Nat.cast_nonneg (α:=ℝ) r]
  have h₀ := early_room s
  have ht := s.time
  exact to_flow P H s.range s.temp_pos (by omega) (by omega) _ hg (s.past hs)
    (by unfold smallRate; positivity) (s.speed_long hy) (s.decay hs)

include P in
theorem medium (s : Scale D d R l p b x T) (ha : A.Nonempty) (hc : C.Nonempty)
    (dis : Disjoint A C) (hK : 0 < K) (en : EntropyBound Λ H.σ (K*b)) :
    kms (ends Λ H.σ dis) ≤ √(finalConstant*(allowance D d R K * (1+p)))/x := by
  let B := allowance D d R K * (1+p)
  obtain ⟨hA,hB,hC⟩ := allowance_aux D d R hK.le
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (by simp)
  have h₀ : 0 ≤ B := zero_le_one.trans hb
  have h₁ : K*p ≤ B :=
    mul_le_mul hB (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _) (zero_le_one.trans hA)
  have h₂ : 128*R^2*siteCost D d R*p ≤ B :=
    mul_le_mul hC (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _) (zero_le_one.trans hA)
  have hv : ∀ j, l/8 ≤ j → j ≤ l → P.decline H.σ j ≤ B :=
    fun _ hi hj => (info P H.σ en hK.le s.temp s.length hi hj).trans h₁
  have hx : 0 < x := s.x0
  obtain ⟨i,j,hi,e,hj,hd,hij⟩ := bands (k:=⌈x^4⌉₊) (Nat.ceil_pos.mpr (by positivity))
    s.bands_room.1 (P.decline H.σ) (hv (l/3) (by omega) (by omega))
      (fun _ => cmi_pos _ H.E.faithful (P.disjoint_end _))
  let N := frame dis
  let μ := Λ.onCut A H.σ
  let L := manyCuts P R
  have hh : Typical.residue μ (P.buffers i) - Typical.residue μ (P.buffers j) ≤ B*widthAt x^2 := by
    rw [width_sq,←div_eq_mul_one_div]
    have he := hij.trans (div_le_div_of_nonneg_left h₀ (by positivity : 0 < x^4) (Nat.le_ceil _))
    unfold μ
    linarith only [he,P.residue_front H.σ i,P.residue_front H.σ j]
  have hw := many_nested P R
  have hn : L ≠ [] := List.length_pos_iff.mp (by
    unfold L;rw [many_length];exact (early_length s.range s.many).1)
  have ht : toll D d R p L.length b ≤ B*(L.length:ℝ)^2 := by
    unfold L
    rw [many_length]
    exact partial_toll s.range s.many s.temp_pos.le s.b_le h₂
  have p₀ := precision s.minX s.time s.cutoff
  rw [← ends_kms _ dis]
  exact comparison (ρ:=μ) (show μ.Faithful from faithful_relabel H.E.faithful _)
    hx rfl (width_half s.minX) hb (P.front_before e.le) (before_end P dis (by omega))
    hw hn (early_before P dis R) (early_budget P H s.temp_pos.le)
    (toll_nonneg s.temp_pos.le) ht hh
    (cost_to_end P _ H.E.faithful dis (hv i (by omega) (by omega)))
    (info_at P H.E.faithful dis hv s.range s.many)
    (short_window P H s ha hc hi e hj hd) (rate_small hx.le (by linarith [s.time]))
    (long_window P H s ha hc dis hi (by omega)) p₀

end ThermalSeparability.Canonical
