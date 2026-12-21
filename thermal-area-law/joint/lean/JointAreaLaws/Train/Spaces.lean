import JointAreaLaws.Train.Projection

/-! Project onto a subspace of doubled prefix configurations, without moving any of the remaining indices. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d D : ℕ} (Λ : Box 1 d)

abbrev Half (i : ℕ) := Λ.Basis (Λ.initial i)
abbrev Pre (i : ℕ) := Half Λ i × Half Λ i
abbrev Frame (i D : ℕ) := Matrix (Pre Λ i) (Fin D) ℂ
abbrev Symbol (i : Fin Λ.length) := Fin (Λ.spin (Λ.site i) + 1)

def take (i : ℕ) (x : Λ.Config) : Half Λ i := fun j => x j.val

def replace (i : ℕ) (x : Λ.Config) (p : Half Λ i) :=
  Λ.split (Λ.initial i) (p,((Λ.split (Λ.initial i)).symm x).2)

theorem replace_take (i : ℕ) (x : Λ.Config) : replace Λ i x (take Λ i x) = x :=
  (Λ.split _).apply_symm_apply _

theorem take_replace (i : ℕ) (x : Λ.Config) (p : Half Λ i) : take Λ i (replace Λ i x p) = p :=
  congrArg Prod.fst ((Λ.split _).symm_apply_apply _)

theorem site_at (i : Fin Λ.length) : Λ.site i 0 = i := rfl

theorem site_eq (a : Λ.Point) (i : Fin Λ.length) (h : (a 0).val = i.val) : a = Λ.site i := by
  funext j
  rw [Subsingleton.elim j 0,site_at];exact Fin.ext h

theorem replace_out {i : ℕ} (x : Λ.Config) (p : Half Λ i) (a : Λ.Point) (h : i ≤ (a 0).val) :
    replace Λ i x p a = x a :=
  Λ.split_out _ _ _ (by simp [Box.initial,h])

theorem replace_in {i : ℕ} (x : Λ.Config) (p : Half Λ i) (a : ↥(Λ.initial i)) :
    replace Λ i x p a.val = p a := Λ.split_in _ _ _ a.property

def adjoin (i : Fin Λ.length) (p : Half Λ i.val) (u : Symbol Λ i) : Half Λ (i.val+1) :=
  take Λ (i.val+1) (replace Λ i.val (Function.update (fun _ => 0 : Λ.Config) (Λ.site i) u) p)

theorem extension (i : Fin Λ.length) (x : Λ.Config) (p : Half Λ i.val) :
    take Λ (i.val+1) (replace Λ i.val x p) = adjoin Λ i p (x (Λ.site i)) := by
  funext a
  have ha : (a.val 0).val < i.val+1 := (mem_filter.mp a.property).2
  by_cases he : (a.val 0).val < i.val
  · have hm : a.val ∈ Λ.initial i.val := mem_filter.mpr ⟨mem_univ _,he⟩
    exact (replace_in Λ _ _ ⟨_,hm⟩).trans (replace_in Λ _ _ ⟨_,hm⟩).symm
  have hj := site_eq Λ a.val i (by omega)
  simp only [adjoin,take,replace_out Λ _ _ a.val (le_of_not_gt he)]
  exact (show ∀ j : Λ.Point, j = Λ.site i → x j =
    Function.update (fun _ => 0 : Λ.Config) (Λ.site i) (x (Λ.site i)) j by
    rintro _ rfl;simp) _ hj

def flattenAt (i : ℕ) (M : Op Λ.Config) := flatten (Λ.across (Λ.initial i) M)

theorem flat_error (i : ℕ) (M N : Op Λ.Config) :
    matHsNorm (flattenAt Λ i M - flattenAt Λ i N) = matHsNorm (M-N) := by
  rw [flattenAt,flattenAt,← flatten_sub,flatten_hs]
  change matHsNorm ((M-N).submatrix _ _) = _
  rw [← sx_half,sx_relabel,sx_half]

variable {Λ} {i : ℕ}

def project (U : Frame Λ i D) (M : Op Λ.Config) : Op Λ.Config :=
  Matrix.of fun x y => ∑ p : Pre Λ i,
    (U*Uᴴ) (take Λ i x,take Λ i y) p * M (replace Λ i x p.1) (replace Λ i y p.2)

theorem flat_project (U : Frame Λ i D) (M : Op Λ.Config) :
    flattenAt Λ i (project U M) = flattenAt Λ i M * (U*Uᴴ) := by
  have he (x y) : star ((U*Uᴴ) x y) = (U*Uᴴ) y x :=
    congrArg (fun L : Op (Pre Λ i) => L y x) (show (U*Uᴴ)ᴴ = U*Uᴴ by
      rw [conjTranspose_mul,conjTranspose_conjTranspose])
  have ht (p q) : take Λ i (Λ.split (Λ.initial i) (p,q)) = p :=
    congrArg Prod.fst ((Λ.split _).symm_apply_apply _)
  ext ⟨x,y⟩ ⟨p,q⟩
  conv_rhs => rw [Matrix.mul_apply]
  simp only [flattenAt,flatten,of_apply,Box.across,submatrix_apply,project,ht,replace,
    Equiv.symm_apply_apply,star_sum,StarMul.star_mul,he]

theorem projection_step {U : Frame Λ i D} (hu : IsFrame U) (M N : Op Λ.Config) :
    matHsNorm (M-project U N) ≤ matHsNorm (M-project U M) + matHsNorm (M-N) := by
  have h := hs_triangle (M-project U M) (project U M-project U N)
  rw [sub_add_sub_cancel] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [← flat_error Λ i,flat_project,flat_project,← Matrix.sub_mul]
  exact (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
    ((mul_le_of_le_one_right (matHsNorm_nonneg _) hu.norm).trans_eq (flat_error Λ i M N))

def Accessible (Λ : Box 1 d) (M : Op Λ.Config) (D : ℕ) (δ : ℝ) : Prop :=
  ∀ i : ℕ,0 < i → i < Λ.length →
    ∃ Y, osr Y ≤ D ∧ matHsNorm (Λ.across (Λ.initial i) M - Y) ≤ δ

theorem frames {M : Op Λ.Config} {δ : ℝ} (h : Accessible Λ M D δ)
    (hi : 0 < i) (hn : i < Λ.length) :
    ∃ U : Frame Λ i D,IsFrame U ∧ matHsNorm (M-project U M) ≤ δ := by
  obtain ⟨Y,hy,he⟩ := h i hi hn
  obtain ⟨U,hu,hU⟩ := project_error (flattenAt Λ i M) (flatten Y) hy
  refine ⟨U,hu,?_⟩
  rw [← flat_error Λ i,flat_project]
  exact hU.trans (by rw [flattenAt,← flatten_sub,flatten_hs];exact he)


end JointAreaLaws.Trains
