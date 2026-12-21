import JointAreaLaws.Distill.Supply
import JointAreaLaws.Cells.Place
import JointAreaLaws.Decode.Robust
import JointAreaLaws.Plane.Factors

/-! Encode each site of each independent system by a disjoint block
of physical sites. The basis equivalence must respect these blocks. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

structure Tiling {m n d e : ℕ} (Λ : Box m d) (Γ : Box n e) (I : Type) where
  addr : Γ.Point → I × Λ.Point
  view : Γ.Config ≃ (I → Λ.Config)
  cell : ∀ (x y : Γ.Config) (i : I) (s : Λ.Point),
    view x i s = view y i s ↔ ∀ z, addr z = (i,s) → x z = y z

namespace Tiling
variable {m n d e R r : ℕ} {Λ : Box m d} {Γ : Box n e} {I : Type} [Fintype I] [DecidableEq I]
  (K : Tiling Λ Γ I)

def region (i : I) (Z : Λ.Region) : Γ.Region :=
  univ.filter (fun z => (K.addr z).1=i ∧ (K.addr z).2 ∈ Z)

def allRows (Z : Λ.Region) : Γ.Region := univ.filter (fun z => (K.addr z).2 ∈ Z)

def Range (R r : ℕ) := ∀ x y : Γ.Point,(K.addr x).1=(K.addr y).1 →
  Λ.distance (K.addr x).2 (K.addr y).2 ≤ R → Γ.distance x y ≤ r

omit [Fintype I] in
theorem mem (i : I) (Z : Λ.Region) (z : Γ.Point) :
    z ∈ K.region i Z ↔ (K.addr z).1=i ∧ (K.addr z).2 ∈ Z := by simp [region]

omit [Fintype I] [DecidableEq I] in
theorem mem_all (Z : Λ.Region) (z : Γ.Point) :
    z ∈ K.allRows Z ↔ (K.addr z).2 ∈ Z := by simp [allRows]

omit [Fintype I] [DecidableEq I] in
theorem agree_all (Z : Λ.Region) (x y : Γ.Config) :
    Γ.Agree (K.allRows Z) x y ↔ ∀ i,Λ.Agree Z (K.view x i) (K.view y i) := by
  constructor
  · intro h i s hs
    apply (K.cell x y i s).mpr
    exact fun z hz => h z ((K.mem_all _ _).mpr (by rw [hz];exact hs))
  intro h z hz
  exact (K.cell x y _ _).mp (h _ _ ((K.mem_all _ _).mp hz)) z rfl

omit [Fintype I] [DecidableEq I] in
theorem agree_compl (Z : Λ.Region) (x y : Γ.Config) :
    Γ.Agree (K.allRows Z)ᶜ x y ↔ ∀ i,Λ.Agree Zᶜ (K.view x i) (K.view y i) := by
  rw [show (K.allRows Z)ᶜ = K.allRows Zᶜ by ext; simp [mem_all],agree_all]

omit [Fintype I] in
theorem agree_in (i : I) (Z : Λ.Region) (x y : Γ.Config) (h : Γ.Agree (K.region i Z) x y) :
    Λ.Agree Z (K.view x i) (K.view y i) := by
  intro s hs
  apply (K.cell x y i s).mpr
  exact fun z hz => h z ((K.mem _ _ _).mpr (by rw [hz];exact ⟨rfl,hs⟩))

omit [Fintype I] in
theorem agree_out (i : I) (Z : Λ.Region) (x y : Γ.Config) :
    Γ.Agree (K.region i Z)ᶜ x y ↔ Λ.Agree Zᶜ (K.view x i) (K.view y i) ∧
      ∀ j,j ≠ i → K.view x j = K.view y j := by
  constructor
  · intro h
    constructor
    · intro s hs
      apply (K.cell x y i s).mpr
      exact fun z hz => h z (by simp [mem,hz,mem_compl.mp hs])
    intro j hj
    funext s
    apply (K.cell x y j s).mpr
    exact fun z hz => h z (by simp [mem,hz,hj])
  rintro ⟨h,h'⟩ z hz
  apply (K.cell x y (K.addr z).1 (K.addr z).2).mp _ z rfl
  by_cases he : (K.addr z).1=i
  · rw [he]
    exact h _ (mem_compl.mpr fun hs => mem_compl.mp hz ((K.mem _ _ _).mpr ⟨he,hs⟩))
  exact congrFun (h' _ he) _

def liftRow (i : I) : Op Λ.Config →⋆ₐ[ℂ] Op Γ.Config :=
  (renameOp K.view).comp (onFactor (funSplitAt i Λ.Config))

theorem entry (i : I) (M : Op Λ.Config) (x y : Γ.Config) :
    K.liftRow i M x y =
      if ∀ j,j ≠ i → K.view x j = K.view y j then M (K.view x i) (K.view y i) else 0 := by
  change onFactor (funSplitAt i Λ.Config) M (K.view x) (K.view y) = _
  rw [← Decode.factor_ident,Decode.factor_entry]

theorem support (i : I) {M : Op Λ.Config} {Z : Λ.Region} (h : Λ.Supported Z M) :
    Γ.Supported (K.region i Z) (K.liftRow i M) := by
  have hu : Cells.Acts (Λ := Λ) (Equiv.refl Λ.Config) Z M := h
  refine Cells.by_entry (e := Equiv.refl Γ.Config) (M := K.liftRow i M) (A := K.region i Z) ?_ ?_
  · intro x y x' y' hx hy h₁ h₂
    obtain ⟨ha,hb⟩ := (K.agree_out i Z x y).mp h₁
    obtain ⟨hc,hd⟩ := (K.agree_out i Z x' y').mp h₂
    rw [entry,entry,if_pos hb,if_pos hd]
    exact hu.stable (x := K.view x i) (y := K.view y i) (x' := K.view x' i) (y' := K.view y' i)
      (K.agree_in _ _ _ _ hx) (K.agree_in _ _ _ _ hy) ha hc
  intro x y hz
  rw [entry]
  split
  · rename_i he
    exact hu.zero_off (x := K.view x i) (y := K.view y i)
      (fun ho => hz ((K.agree_out i Z x y).mpr ⟨ho,he⟩))
  rfl

end Tiling
end JointAreaLaws.Distill
