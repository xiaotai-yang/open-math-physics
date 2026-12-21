import ThermalSeparability.Powers.Site

/-! Products in increasing order of support. Normalizing each factor to
operator norm one transfers a single scalar to the residual Gram matrix. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

abbrev Plan (A : Type) := List (Slot A)
abbrev Word (A : Type) := List (Factor A)
variable (F G : Word A) (t : ℝ)

def shape (F : Word A) : Plan A := F.map Factor.tag
def product (F : Word A) : Op A := (F.map Factor.op).prod
def levy (F : Word A) (t : ℝ) : ℝ := (F.map fun f => f.amount t).sum
def Good (F : Word A) : Prop := ∀ f ∈ F, f.good
def Normal (F : Word A) : Prop := ∀ f ∈ F, f.normal
def Nonneg (S : Plan A) (t : ℝ) := ∀ s ∈ S, 0 ≤ s.u t
def Active (S : Plan A) (t : ℝ) := ∀ s ∈ S, 0 < s.u t
def Nested (S : Plan A) := S.Pairwise fun s r => s.D.Before r.D

def total (F : Word A) (t : ℝ) (Z : Op A) := levy F t + fee (2*t) Z / 2

def Represents (S : Plan A) (X : Op A) (F : Word A) (Z : Op A) :=
  shape F = S ∧ Good F ∧ Z.PosDef ∧ push (product F) Z = X

def Best (S : Plan A) (X : Op A) (t : ℝ) (F : Word A) (Z : Op A) :=
  Represents S X F Z ∧ Normal F ∧ ∀ G W, Represents S X G W → total F t Z ≤ total G t W

section
variable (f : Factor A)
omit [Fintype A] [DecidableEq A] in
@[simp] theorem shape_nil : shape ([] : Word A) = [] := rfl
@[simp] theorem product_nil : product ([] : Word A) = 1 := rfl
omit [Fintype A] [DecidableEq A] in
@[simp] theorem levy_nil : levy ([] : Word A) t = 0 := rfl
omit [Fintype A] [DecidableEq A] in
@[simp] theorem shape_cons : shape (f::F) = f.tag :: shape F := rfl
omit [Fintype A] [DecidableEq A] in
@[simp] theorem shape_append : shape (F++G) = shape F ++ shape G := List.map_append
@[simp] theorem product_cons : product (f::F) = f.op * product F := rfl
@[simp] theorem product_append : product (F++G) = product F * product G := by
  simp [product]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem levy_cons : levy (f::F) t = f.amount t + levy F t := rfl
omit [Fintype A] [DecidableEq A] in
@[simp] theorem levy_append : levy (F++G) t = levy F t + levy G t := by simp [levy]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem good_cons : Good (f::F) ↔ f.good ∧ Good F := by simp [Good]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem good_append : Good (F++G) ↔ Good F ∧ Good G := by simp [Good,or_imp,forall_and]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem normal_cons : Normal (f::F) ↔ f.normal ∧ Normal F := by simp [Normal]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem normal_append : Normal (F++G) ↔ Normal F ∧ Normal G := by
  simp [Normal,or_imp,forall_and]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem good_nil : Good ([] : Word A) := by simp [Good]
omit [Fintype A] [DecidableEq A] in
@[simp] theorem normal_nil : Normal ([] : Word A) := by simp [Normal]

end
variable {F G t} {S : Plan A} {Z : Op A}

theorem Good.unit (h : Good F) : IsUnit (product F) :=
  List.prod_isUnit fun _ k => by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp k
    exact f.unit (h f hf)

theorem Normal.valid (h : Normal F) (g : IsUnit (product F)) : Good F := by
  induction F with
  | nil => exact good_nil
  | cons f F ih =>
    rw [normal_cons] at h
    rw [product_cons,IsUnit.mul_iff] at g
    exact (good_cons ..).mpr ⟨f.valid h.1 g.1,ih h.2 g.2⟩

omit [Fintype A] [DecidableEq A] in
theorem levy_nonneg (h : Normal F) (g : Good F) (t : ℝ) : 0 ≤ levy F t := by
  refine List.sum_nonneg fun a hm => ?_
  obtain ⟨f,k,rfl⟩ := List.mem_map.mp hm
  exact f.cost_nonneg t (h f k) (g f k)

theorem normal_form (h : Good F) (t : ℝ) :
    ∃ (G : Word A) (c : ℝ), 0 < c ∧ Normal G ∧ shape G = shape F ∧
      product F = (c:ℂ) • product G ∧ levy F t = log c + levy G t := by
  induction F with
  | nil => exact ⟨[],1,zero_lt_one,normal_nil,rfl,by simp,by simp⟩
  | cons f F ih =>
    rw [good_cons] at h
    obtain ⟨G,c,hc,hg,he,hm,hl⟩ := ih h.2
    let d := ‖f.C‖
    have hd : 0 < d := pd_norm h.1
    let g : Factor A := ⟨f.tag,(d⁻¹:ℂ) • f.C⟩
    have hv : g.normal := by
      refine ⟨?_,?_⟩
      · change ((d⁻¹:ℂ) • f.C).PosSemidef
        rw [← Complex.ofReal_inv]
        exact (posDef_smul_real h.1 (inv_pos.mpr hd)).posSemidef
      change ‖(d⁻¹:ℂ) • f.C‖ = 1
      rw [norm_smul,norm_inv,Complex.norm_real,norm_of_nonneg hd.le]
      exact inv_mul_cancel₀ hd.ne'
    have hfg : f.op = (d:ℂ) • g.op := by
      change f.tag.D.inc f.C = (d:ℂ) • f.tag.D.inc ((d⁻¹:ℂ) • f.C)
      rw [map_smul,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hd.ne')]
    refine ⟨g::G,d*c,mul_pos hd hc,(normal_cons ..).mpr ⟨hv,hg⟩,by rw [shape_cons,shape_cons,he],?_,?_⟩
    · rw [product_cons,product_cons,hm,hfg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]
    have ha : g.amount t = f.amount t - log d := orientation h.1 _
    rw [levy_cons,levy_cons,ha,log_mul hd.ne' hc.ne',hl]
    ring

theorem Represents.normalize [Nonempty A] (h : Represents S X F Z) (t : ℝ) :
    ∃ G W, Represents S X G W ∧ Normal G ∧ total F t Z = total G t W := by
  obtain ⟨G,c,hc,hg,he,hm,hl⟩ := normal_form h.2.1 t
  let W := ((c^2:ℝ):ℂ) • Z
  have hw := posDef_smul_real h.2.2.1 (pow_pos hc 2)
  have e : push (product G) W = X := by
    rw [←h.2.2.2,hm,rescale_push]
    simp only [push,W,Matrix.mul_smul,Matrix.smul_mul]
  have hu := (push_pd h.2.2.1 h.2.1.unit).isUnit
  rw [h.2.2.2,←e,push] at hu
  have hv := (IsUnit.mul_iff.mp hu).1
  refine ⟨G,W,⟨he.trans h.1,hg.valid (IsUnit.mul_iff.mp hv).1,hw,e⟩,hg,?_⟩
  unfold total W
  rw [hl,fee_scale h.2.2.1 _ (pow_pos hc 2),log_pow]
  push_cast
  ring

end ThermalSeparability.Powers
