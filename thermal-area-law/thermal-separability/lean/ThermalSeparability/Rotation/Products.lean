import ThermalSeparability.Rotation.Balance
import ThermalSeparability.Typical.Replication

/-! Products of the two types of marginal rotations. The order of
the inverse buffer rotations is the reverse of the physical order. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

open Typical

def physical (ρ : State (A × B)) (L : List (Powers.Site B)) (z : ℂ) :=
  (L.map fun P => α ρ P z).prod

def buffers (ρ : State (A × B)) (L : List (Powers.Site B)) (z : ℂ) :=
  (L.reverse.map fun P => β ρ P (-z)).prod

def chain (ρ : State (A × B)) (L : List (Powers.Site B)) (z : ℂ) :=
  buffers ρ L z * physical ρ L z

def combined (ρ : State (A × B)) (Q : Powers.Site B) (L : List (Powers.Site B)) (z : ℂ) :=
  balance ρ Q z (chain ρ L (z/L.length))

variable {L : List (Powers.Site B)} {s : ℝ}

theorem chain_snoc (ρ : State (A × B)) (L : List (Powers.Site B)) (P : Powers.Site B)
    (z : ℂ) : chain ρ (L++[P]) z = β ρ P (-z) * chain ρ L z * α ρ P z := by
  simp [chain,physical,buffers,Matrix.mul_assoc]

theorem chain_empty (ρ : State (A × B)) (z : ℂ) : chain ρ [] z = 1 := by simp [chain,physical,buffers]

theorem chain_supported (ρ : State (A × B)) (h : ∀ P ∈ L, P.Before Q) (z : ℂ) :
    (Q.add A).Contains (chain ρ L z) := by
  induction L using List.reverseRecOn with
  | nil => rw [chain_empty];exact .one _
  | append_singleton L P ih =>
    have k := h P (by simp)
    rw [chain_snoc]
    have a : (Q.add A).Contains (α ρ P z) := k.add _
    have b : (Q.add A).Contains (β ρ P (-z)) :=
      (P.skip_before.trans k.add) _
    exact (b.mul (ih (fun p e => h p (by simp [e])))).mul a

theorem speed_change {A : Type} [Fintype A] [DecidableEq A] {ρ : State A}
    {F : ℂ → Op A} (hf : PowerPath ρ F s) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    PowerPath ρ (fun z => F (↑a * z)) (a*s) where
  diff := hf.diff.comp ((differentiable_const _).mul differentiable_id)
  bound := by
    obtain ⟨C,hC,e⟩ := hf.bound
    refine ⟨C,hC,fun z hl hr => e _ ?_ ?_⟩ <;> rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] <;> nlinarith
  start := by rw [mul_zero,hf.start]
  slope := by
    obtain ⟨X,d,h⟩ := hf.slope
    have dh : HasDerivAt (fun z : ℂ => F (↑a*z)) ((a:ℂ) • X) 0 := by
      have e : HasDerivAt (fun z : ℂ => (a:ℂ)*z) (a:ℂ) 0 := by
        simpa using (hasDerivAt_id' (0:ℂ)).const_mul (a:ℂ)
      exact (show HasDerivAt F X ((a:ℂ)*0) by rwa [mul_zero]).scomp _ e
    exact ⟨_,dh,by rw [State.mean_smul,h,Complex.ofReal_mul,mul_neg]⟩
  unit t := by rw [show (a:ℂ)*axis t = axis (a*t) by simp [axis,mul_assoc]];exact hf.unit _

theorem chain_path (hp : ρ.Faithful) (L : List (Powers.Site B)) :
    PowerPath ρ (chain ρ L) (L.map (residue ρ)).sum := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [funext (chain_empty ρ), List.map_nil, List.sum_nil]
    exact ⟨differentiable_const _,⟨_,norm_nonneg _,fun _ _ _ => le_rfl⟩,rfl,
      ⟨0,hasDerivAt_const _ _,by simp [State.mean]⟩,fun _ => unitary_one _⟩
  | append_singleton L P ih =>
    have b := PowerPath.neg (P.skip A).inc ((P.skip A).faithful hp) ((P.skip A).mean ρ)
    have a := PowerPath.pos (P.add A).inc ((P.add A).faithful hp) ((P.add A).mean ρ)
    have e : (L.map (residue ρ)).sum + residue ρ P =
        -S ((P.skip A).red ρ) + (L.map (residue ρ)).sum + S ((P.add A).red ρ) := by
      rw [residue,prefixEntropy,bufferEntropy,S_congr (P.skip_red ρ)]
      ring!
    rw [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,e,
      show chain ρ (L++[P]) = _ from funext (chain_snoc ρ L P)]
    exact (b.mul ih).mul a

def bill (ρ : State (A × B)) (Q : Powers.Site B) (L : List (Powers.Site B)) :=
  ((L.length:ℝ)⁻¹ * (L.map (residue ρ)).sum) - residue ρ Q

theorem combined_path (hp : ρ.Faithful) (Q : Powers.Site B) (L : List (Powers.Site B)) :
    PowerPath ρ (combined ρ Q L) (bill ρ Q L) := by
  have a := PowerPath.neg (Q.add A).inc ((Q.add A).faithful hp) ((Q.add A).mean ρ)
  have b := PowerPath.pos (Q.skip A).inc ((Q.skip A).faithful hp) ((Q.skip A).mean ρ)
  have le : (L.length:ℝ)⁻¹ ≤ 1 := by
    by_cases h : L.length = 0
    · simp [h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have q := speed_change (chain_path hp L) (by positivity) le
  have e : bill ρ Q L = S ((Q.skip A).red ρ) +
      ((L.length:ℝ)⁻¹ * (L.map (residue ρ)).sum) + -S ((Q.add A).red ρ) := by
    rw [bill,residue,prefixEntropy,bufferEntropy,S_congr (Q.skip_red ρ)];ring!
  rw [e]
  have k := (b.mul q).mul a
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast] at k
  unfold combined
  simp only [div_eq_mul_inv,mul_comm _ (L.length:ℂ)⁻¹]
  exact k

end ThermalSeparability.Rotation
