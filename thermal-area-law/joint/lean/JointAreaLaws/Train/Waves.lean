import JointAreaLaws.Train.Stable

/-! Orthogonal slices of a chain suffix. Prefixes are set to zero, so the norms count each suffix only once. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower
variable {d D : ℕ} {Λ : Box 1 d}

def fixed (i : ℕ) (x : Λ.Config) := ∀ p,(p 0).val < i → x p = 0
instance (i : ℕ) (x : Λ.Config) : Decidable (fixed i x) := Classical.propDecidable _

abbrev Tail (Λ : Box 1 d) (i : ℕ) := {x : Λ.Config // fixed i x}
abbrev Pair (Λ : Box 1 d) (i : ℕ) := Tail Λ i × Tail Λ i
abbrev Wave (Λ : Box 1 d) (i D : ℕ) := Pair Λ i → Fin D → ℂ

def set (i : Fin Λ.length) (x : Tail Λ (i.val+1)) (a : Symbol Λ i) : Tail Λ i.val :=
  ⟨Function.update x.val (Λ.site i) a,by
    intro p hp
    rw [Function.update_of_ne (by rintro rfl;rw [site_at] at hp;omega : p ≠ Λ.site i)]
    exact x.property p (by omega)⟩

def clear (i : Fin Λ.length) (x : Tail Λ i.val) : Tail Λ (i.val+1) :=
  ⟨Function.update x.val (Λ.site i) 0,by
    intro p hp
    by_cases he : (p 0).val < i.val
    · rw [Function.update_of_ne (by rintro rfl;rw [site_at] at he;omega : p ≠ Λ.site i)]
      exact x.property p he
    have heq := site_eq Λ p i (by omega)
    subst p;rw [Function.update_self]⟩

def peel (i : Fin Λ.length) : Tail Λ (i.val+1) × Symbol Λ i ≃ Tail Λ i.val where
  toFun z := set i z.1 z.2
  invFun x := (clear i x,x.val (Λ.site i))
  left_inv z := by
    rcases z with ⟨x,a⟩
    refine Prod.ext (Subtype.ext ?_) (Function.update_self _ _ _)
    have hh : x.val (Λ.site i) = 0 := x.property _ (by rw [site_at];omega)
    simp only [clear,set,Function.update_idem]
    rw [← hh,Function.update_eq_self]
  right_inv x := Subtype.ext (by simp [set,clear])

def split (i : Fin Λ.length) : Pair Λ (i.val+1) × (Symbol Λ i × Symbol Λ i) ≃ Pair Λ i.val :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (peel i) (peel i))

def size {i : ℕ} (v : Wave Λ i D) := len (Function.uncurry v)

theorem size_nn {i : ℕ} (v : Wave Λ i D) : 0 ≤ size v := Wire.len_nn _
theorem size_sq {i : ℕ} (v : Wave Λ i D) : (size v)^2 = ∑ x,mass (v x) := by
  rw [size,len_sq,mass,Fintype.sum_prod_type];rfl
theorem size_add {i : ℕ} (v w : Wave Λ i D) : size (v+w) ≤ size v + size w :=
  len_add (Function.uncurry v) (Function.uncurry w)

def move (i : Fin Λ.length) (A : Symbol Λ i → Symbol Λ i → Op (Fin D))
    (v : Wave Λ (i.val+1) D) : Wave Λ i.val D :=
  fun z => let p := (split i).symm z; A p.2.1 p.2.2 *ᵥ v p.1

theorem move_size (i : Fin Λ.length) (A : Symbol Λ i → Symbol Λ i → Op (Fin D))
    (v : Wave Λ (i.val+1) D) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w,(∑ a,∑ b,mass (A a b *ᵥ w)) ≤ c^2*mass w) :
    size (move i A v) ≤ c * size v := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (size_nn _))
  rw [size_sq,← Equiv.sum_comp (split i),Fintype.sum_prod_type,mul_pow,size_sq,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [move,Equiv.symm_apply_apply]
  exact h _

def tailVec [NeZero D] (T : Core Λ D) (i : ℕ) : Wave Λ i D :=
  fun p j => suffix T i p.1.val p.2.val j 0

theorem after_set (T : Core Λ D) (i : Fin Λ.length) (x y : Tail Λ (i.val+1)) (a b) :
    suffix T (i.val+1) (set i x a).val (set i y b).val = suffix T (i.val+1) x.val y.val := by
  unfold suffix
  apply congrArg List.prod
  refine List.ext_getElem (by simp [letters]) ?_
  intro j h g
  simp only [List.getElem_drop,letters,List.getElem_ofFn,set]
  have hn (k : Fin Λ.length) (hk : i.val < k.val) : Λ.site k ≠ Λ.site i := by
    intro he
    have ha := congrFun he 0
    rw [site_at,site_at] at ha;omega
  rw [Function.update_of_ne (hn _ (by dsimp;omega)),Function.update_of_ne (hn _ (by dsimp;omega))]

variable [NeZero D]

theorem tail_rec (T : Core Λ D) (i : Fin Λ.length) :
    tailVec T i.val = move i (T i) (tailVec T (i.val+1)) := by
  funext p
  obtain ⟨⟨⟨x,y⟩,a,b⟩,rfl⟩ := (split i).surjective p
  rw [move,Equiv.symm_apply_apply]
  funext j
  change suffix T i.val (set i x a).val (set i y b).val j 0 = _
  rw [suffix_next,after_set,Matrix.mul_apply]
  simp only [set,Function.update_self];rfl

theorem tail_last (T : Core Λ D) : size (tailVec T Λ.length) = 1 := by
  haveI : Unique (Tail Λ Λ.length) :=
    ⟨⟨⟨fun _ => 0,fun _ _ => rfl⟩⟩,fun x => Subtype.ext (funext fun p => x.property p (p 0).isLt)⟩
  apply (sq_eq_sq₀ (size_nn _) zero_le_one).mp
  rw [size_sq,Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_unique]
  simp [mass,tailVec,suffix_stop,Matrix.one_apply,apply_ite norm]

theorem tail_norm {T : Core Λ D} (ht : Stable T) (i : ℕ) (hi : i ≤ Λ.length) :
    size (tailVec T i) ≤ 1 := by
  induction hi using Nat.decreasingInduction with
  | self => exact (tail_last T).le
  | of_succ i hi ih =>
    let j : Fin Λ.length := ⟨i,hi⟩
    change size (tailVec T j.val) ≤ _
    rw [tail_rec]
    exact (move_size _ _ _ zero_le_one (by simpa using ht j)).trans (by rwa [one_mul])


end JointAreaLaws.Trains
