import JointAreaLaws.Input.Source

/-! Register and table bounds for every valid input, uniform in the order of the nonzero terms. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d R k p : ℕ} {Λ : Box 1 d} {Z : Λ.Region} {X : Op Λ.Config}

theorem digit_bound {z : ℝ} (h : |z| ≤ (2:ℝ)^p) : (digit p z).natAbs ≤ 2^(p+p) := by
  have he : |z * 2^p| ≤ (2:ℝ)^(p+p) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^p),pow_add]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hv := abs_le.mp he
  have h₁ : -(2^(p+p):ℤ) ≤ digit p z := Int.le_floor.mpr (by push_cast;exact hv.1)
  have h₂ : digit p z ≤ (2^(p+p):ℤ) := by
    rw [← Int.cast_le (R := ℝ),digit]
    push_cast
    exact (Int.floor_le _).trans hv.2
  have hh : |digit p z| ≤ (2:ℤ)^(p+p) := abs_le.mpr ⟨h₁,h₂⟩
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem digit_length {z : ℝ} (h : |z| ≤ (2:ℝ)^p) :
    (bits (digit p z)).length ≤ 4*p+4 := by
  have ht : (digit p z).natAbs.size ≤ p+p+1 := Nat.size_le.mpr
    ((digit_bound h).trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega)))
  rw [int_bits,bit_pair,List.length_append,digits_count,bit_bool,List.length_singleton]
  omega

theorem sample_length {z : ℂ} (h : ‖z‖ ≤ 1) :
    (bits (sample p z)).length ≤ 8*p+8 := by
  have hb := h.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := p))
  have he := digit_length ((Complex.abs_re_le_norm z).trans hb)
  have hi := digit_length ((Complex.abs_im_le_norm z).trans hb)
  rw [sample,bit_pair,List.length_append]
  omega

def recordLength (d k p : ℕ) := k*(2*p+2)+1 + ((d^k)^2*(8*p+9)+1)

theorem record_length (hp : Λ.length < 2^p) (hk : Z.card ≤ k) (hx : ‖X‖ ≤ 1) :
    (bits (record p Z X)).length ≤ recordLength d k p := by
  have hv : ∀ i ∈ sites Z,(bits i).length ≤ 2*p+1 := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_sites.mp hi
    have hm : pos x < Λ.length := (x 0).isLt
    rw [digits_count]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le.mpr (hm.trans hp))) _
  have hw : ∀ z ∈ (record p Z X).2,(bits z).length ≤ 8*p+8 := by
    intro z hz
    obtain ⟨l,hl,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact sample_length ((entry_le_norm _ _ _).trans hx)
  have ht : (record p Z X).2.length = (d^Z.card)^2 := by
    have he := record_complete p Z X
    simpa only [Table.complete,record,sites_length] using he
  have hd : 1 ≤ d := le_trans (Nat.succ_pos _) (Λ.bound (fun _ => 0))
  have hg := length_le _ hv
  rw [sites_length] at hg
  have hu := length_le _ hw
  rw [ht] at hu
  rw [pair_length]
  exact Nat.add_le_add (hg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _))
    (hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right hd hk) _)) _))

variable {I : Type} {r : I → ℕ} {S : I → Source d R}

theorem small_recordLength (d k : ℕ) {p : I → ℕ} (hp : Small r p) :
    Small r fun i => recordLength d k (p i) :=
  ((((hp.scale 2).add_right 2).scale k).add_right 1).add
    ((((hp.scale 8).add_right 9).scale ((d^k)^2)).add_right 1)

theorem small_digit {p : I → ℕ} {z : I → ℝ} (hp : Small r p) (hz : ∀ i,|z i| ≤ 2^(p i)) :
    Size r fun i => digit (p i) (z i) :=
  ((hp.scale 4).add_right 4).mono fun _ => digit_length (hz _)

theorem Source.size (hp : Small r fun i => (S i).p) : Size r fun i => (S i).Λ.length :=
  (hp.mono (a := fun i => (S i).Λ.length.size) fun i => Nat.size_le.mpr (S i).length_le).nat_size

theorem Source.valid (hp : Small r fun i => (S i).p) :
    Valid d r (fun i => (S i).Λ.length) (fun i => (S i).chain) where
  count := (Linear.bound _ _).mono fun _ => (dimensions_length _).le
  addresses := by
    obtain ⟨q,hq⟩ := Small.const r (2*d+1)
    refine ⟨q,?_⟩
    intro i x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    rw [digits_count]
    apply le_trans _ (hq i)
    have hh := (S i).Λ.bound ((S i).Λ.site j)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.size_le.mpr (hh.trans_lt Nat.lt_two_pow_self))) _
  header := hp.encoded.prod ((hp.mono (fun i => (S i).accuracy)).encoded.prod
    (small_digit hp fun i => by rw [abs_of_pos (S i).positive];exact (S i).energy_le))
  total := (Linear.mul (Small.const r (2^(2*R+1)))).mono fun i => by
    simp only [chain,List.length_map]
    exact (S i).count
  terms := by
    obtain ⟨q,hq⟩ := small_recordLength d (2*R+1) hp
    refine ⟨q,?_⟩
    intro i t ht
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp ht
    have hz := (S i).H.range Z (((S i).present Z).mp hZ)
    exact (record_length (S i).length_le (by simpa using Box.card_range hz : Z.card ≤ 2*R+1)
      ((S i).norm Z)).trans (hq i)
  tables := by
    intro i t ht
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp ht
    exact record_complete _ _ _

theorem Experiment.valid {E : I → Experiment d R k} (hp : Small r fun i => (E i).p) :
    TimeValid d r (fun i => (E i).Λ.length) (fun i => (E i).run) where
  basic := Source.valid (S := fun i => (E i).toSource) hp
  probes :=
    (small_digit hp (fun i => (E i).time_le)).prod
      (Size.prod ((small_recordLength d k hp).mono fun i =>
        record_length (E i).length_le (E i).left.limited (E i).left.bound)
        ((small_recordLength d k hp).mono fun i =>
        record_length (E i).length_le (E i).right.limited (E i).right.bound))
  left _ := record_complete _ _ _
  right _ := record_complete _ _ _


end JointAreaLaws.Input
