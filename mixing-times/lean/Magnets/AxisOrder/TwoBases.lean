import Magnets.AxisOrder.Entries

/-!
# Positivity in a pair of bases
Both orders are entrywise. The matrices under the trace may be non-Hermitian.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

structure Frame (μ : Type) [Fintype μ] [DecidableEq μ] where
  view : Op μ →ₐ[ℂ] Op μ
  same (X : Op μ) : tr (view X) = tr X

def Frame.ofPair (U V : Op μ) (a : U * V = 1) (b : V * U = 1) : Frame μ where
  view := AlgHom.mk' {
    toFun := fun M => U*M*V
    map_one' := by rw [mul_one,a]
    map_zero' := by rw [mul_zero,zero_mul]
    map_add' := fun x y => by simp [Matrix.mul_add,Matrix.add_mul]
    map_mul' := fun x y => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V U,b,one_mul]
  } (by
    intro c x
    change U * (c • x) * V = c • (U*x*V)
    rw [Matrix.mul_smul,Matrix.smul_mul])
  same := by
    intro x
    change tr (U*x*V) = tr x
    rw [tr_mul,←Matrix.mul_assoc,b,one_mul]

variable {F : Frame μ}

structure Bright (F : Frame μ) (A : Op μ) : Prop where
  direct : Pos A
  dual : Pos (F.view A)

lemma Bright.one (F : Frame μ) : Bright F 1 :=
  ⟨Pos.one,by rw [map_one];exact Pos.one⟩

lemma Bright.add (p : Bright F A) (h : Bright F B) : Bright F (A+B) :=
  ⟨p.direct.add h.direct,by rw [map_add];exact p.dual.add h.dual⟩

lemma Bright.mul (p : Bright F A) (h : Bright F B) : Bright F (A*B) :=
  ⟨p.direct.mul h.direct,by rw [map_mul];exact p.dual.mul h.dual⟩

lemma Bright.scale (v : 0 ≤ a) (p : Bright F A) : Bright F ((a:ℂ) • A) := by
  constructor
  · erw [Complex.coe_smul]
    exact p.direct.scale v
  rw [map_smul]
  erw [Complex.coe_smul]
  exact p.dual.scale v

lemma Bright.sum (I : Finset ι) {T : ι → Op μ} (p : ∀ i ∈ I, Bright F (T i)) :
    Bright F (∑ i ∈ I, T i) :=
  ⟨Pos.sum I (fun i m => (p i m).direct),by
    rw [map_sum]; exact Pos.sum I (fun i m => (p i m).dual)⟩

def heat (A : Op μ) (s : ℝ) := NormedSpace.exp ((s:ℂ) • A)

lemma heat_zero (A : Op μ) : heat A 0 = 1 := by simp [heat]

lemma Bright.heat (p : Bright F A) (v : 0 ≤ t) : Bright F (heat A t) := by
  have h := p.scale v
  refine ⟨h.direct.exponential,?_⟩
  have y := F.view.toLinearMap.toContinuousLinearMap.hasSum
    (NormedSpace.expSeries_hasSum_exp (𝕂:=ℂ) ((t:ℂ) • A))
  have z := NormedSpace.expSeries_hasSum_exp (𝕂:=ℂ) (F.view ((t:ℂ) • A))
  change HasSum (fun n => F.view (NormedSpace.expSeries ℂ _ n (fun _ => (t:ℂ) • A)))
    (F.view (AxisOrder.heat A t)) at y
  simp only [NormedSpace.expSeries_apply_eq,map_smul,map_pow] at y z
  rw [y.unique z,←map_smul]
  exact h.dual.exponential

lemma Bright.trace (p : Bright F A) : 0 ≤ tr A := p.direct.trace

lemma Bright.lower (p : Bright F A) (h : Pos (F.view B)) : 0 ≤ tr (B*A) := by
  rw [←F.same,map_mul];exact (h.mul p.dual).trace

omit [DecidableEq μ] in
lemma tr_mono (x : Pos (B-A)) (h : Pos X) : tr (A*X) ≤ tr (B*X) :=
  sub_nonneg.mp (by simpa only [Matrix.sub_mul,tr_sub] using (x.mul h).trace)

end Magnets.AxisOrder
