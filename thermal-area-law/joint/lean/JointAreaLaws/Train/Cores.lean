import JointAreaLaws.Train.Spaces

/-! Constructing a single train from the cut subspaces. Multiplying its suffix by the next site realizes one orthogonal projection. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d D : ℕ} {Λ : Box 1 d}

abbrev Core (Λ : Box 1 d) (D : ℕ) :=
  (i : Fin Λ.length) → Symbol Λ i → Symbol Λ i → Op (Fin D)

def letters (T : Core Λ D) (x y : Λ.Config) := List.ofFn (fun i => T i (x (Λ.site i)) (y (Λ.site i)))
def suffix (T : Core Λ D) (i : ℕ) (x y : Λ.Config) : Op (Fin D) := ((letters T x y).drop i).prod

theorem suffix_stop (T : Core Λ D) (x y) : suffix T Λ.length x y = 1 := by
  rw [suffix,List.drop_eq_nil_of_le (by simp [letters]),List.prod_nil]

theorem suffix_next (T : Core Λ D) (i : Fin Λ.length) (x y) :
    suffix T i.val x y = T i (x (Λ.site i)) (y (Λ.site i)) * suffix T (i.val+1) x y := by
  have he : i.val < (letters T x y).length := by simp [letters]
  rw [suffix,List.drop_eq_getElem_cons he,List.prod_cons]
  simp only [letters,List.getElem_ofFn];rfl

theorem suffix_subst (T : Core Λ D) (i : Fin Λ.length) (x y : Λ.Config) (p q) :
    suffix T (i.val+1) (replace Λ i.val x p) (replace Λ i.val y q) =
    suffix T (i.val+1) x y := by
  unfold suffix
  apply congrArg List.prod
  refine List.ext_getElem (by simp [letters]) ?_
  intro j h g
  simp only [List.getElem_drop,letters,List.getElem_ofFn]
  congr 1 <;> exact replace_out Λ _ _ _ (by rw [site_at];dsimp;omega)

abbrev Atlas (Λ : Box 1 d) (D : ℕ) := (i : ℕ) → Frame Λ i D

def nextMatrix (U : Atlas Λ D) (i : Fin Λ.length) (a b : Symbol Λ i) :
    Matrix (Pre Λ i.val) (Fin D) ℂ := Matrix.of fun p k =>
  U (i.val+1) (adjoin Λ i p.1 a,adjoin Λ i p.2 b) k

def cores (U : Atlas Λ D) : Core Λ D := fun i a b => (U i.val)ᴴ * nextMatrix U i a b

variable [NeZero D]

def partialAt (U : Atlas Λ D) (i : ℕ) : Op Λ.Config :=
  Matrix.of fun x y => (U i * suffix (cores U) i x y) (take Λ i x,take Λ i y) 0

def eval (T : Core Λ D) : Op Λ.Config := Matrix.of fun x y => suffix T 0 x y 0 0

theorem partial_next (U : Atlas Λ D) (i : Fin Λ.length) :
    partialAt U i.val = project (U i.val) (partialAt U (i.val+1)) := by
  ext x y
  rw [partialAt,of_apply,suffix_next]
  let a := x (Λ.site i)
  let b := y (Λ.site i)
  let V := nextMatrix U i a b
  let S := suffix (cores U) (i.val+1) x y
  change (U i.val * ((U i.val)ᴴ * V * S)) _ _ = _
  rw [Matrix.mul_assoc (U i.val)ᴴ,← Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro p _
  congr 1
  rw [partialAt,of_apply,suffix_subst,extension,extension,Matrix.mul_apply,Matrix.mul_apply]
  rfl

def initial (Λ : Box 1 d) (D : ℕ) [NeZero D] : Frame Λ 0 D :=
  Matrix.of fun _ i => if i = 0 then 1 else 0

theorem initial_id (Λ : Box 1 d) (D : ℕ) [NeZero D] :
    initial Λ D * (initial Λ D)ᴴ = 1 := by
  have hi (p q : Half Λ 0) : p = q := by
    funext i;have hh : (i.val 0).val < 0 := (mem_filter.mp i.property).2;omega
  ext p q
  have he : p = q := Prod.ext (hi _ _) (hi _ _)
  rw [one_apply,if_pos he]
  simp [initial,Matrix.mul_apply]

def finalConfig (Λ : Box 1 d) (p : Half Λ Λ.length) :=
  Λ.split (Λ.initial Λ.length) (p,fun _ => 0)

theorem final_eq (Λ : Box 1 d) (x) : finalConfig Λ (take Λ Λ.length x) = x := by
  funext a
  have ha : a ∈ Λ.initial Λ.length := mem_filter.mpr ⟨mem_univ _,(a 0).isLt⟩
  exact Λ.split_in _ _ _ ha

def final (M : Op Λ.Config) (D : ℕ) [NeZero D] : Frame Λ Λ.length D :=
  Matrix.of fun p a => if a = 0 then M (finalConfig Λ p.1) (finalConfig Λ p.2) else 0

theorem partial_zero {U : Atlas Λ D} (h : U 0 = initial Λ D) : partialAt U 0 = eval (cores U) := by
  ext x y
  rw [partialAt,of_apply,h]
  simp [initial,Matrix.mul_apply,ite_mul,eval]

theorem partial_last {U : Atlas Λ D} {M : Op Λ.Config} (h : U Λ.length = final M D) :
    partialAt U Λ.length = M := by
  ext x y
  rw [partialAt,of_apply,suffix_stop,Matrix.mul_one,h]
  simp [final,final_eq]


end JointAreaLaws.Trains
