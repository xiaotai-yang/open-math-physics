import JointAreaLaws.Distill.Blocks
import JointAreaLaws.Lower.Subspace

/-! Each local party embeds the computational basis in a classical tag
and a binary quantum register. Only the tag is measured. An embedding may
have unused rows. This isometry assigns zero amplitude to them. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {A B C D U V I L : Type}

def coord (f : A ↪ U × C) (g : B ↪ V × D) : A × B ↪ (U × V) × (C × D) where
  toFun z := (((f z.1).1,(g z.2).1),(f z.1).2,(g z.2).2)
  inj' := by
    intro z w h
    exact Prod.ext (f.injective (congrArg (fun p => (p.1.1,p.2.1)) h))
      (g.injective (congrArg (fun p => (p.1.2,p.2.2)) h))

def branch (f : A ↪ U × C) (g : B ↪ V × D) (v : Vec A B) (t : U × V) : Vec C D :=
  fun z => plant (coord f g) v (t,z)

theorem branch_eq (f : A ↪ U × C) (g : B ↪ V × D) (v : Vec A B) (t : U × V)
    (z : C × D) : branch f g v t z = plant g (fun b =>
      plant f (fun a => v (a,b)) (t.1,z.1)) (t.2,z.2) := by
  have aux (a b) : branch f g v ((f a).1,(g b).1) ((f a).2,(g b).2) = v (a,b) :=
    plant_in (coord f g) v (a,b)
  by_cases hr : (t.2,z.2) ∈ Set.range g
  · obtain ⟨b,hb⟩ := hr
    rw [← hb,plant_in]
    by_cases hl : (t.1,z.1) ∈ Set.range f
    · obtain ⟨a,ha⟩ := hl
      rw [← ha,plant_in]
      simpa only [ha,hb] using aux a b
    rw [plant_out _ _ _ hl]
    exact plant_out _ _ _ (fun ⟨w,hw⟩ => hl ⟨w.1,congrArg (fun p => (p.1.1,p.2.1)) hw⟩)
  rw [plant_out _ _ _ hr]
  exact plant_out _ _ _ (fun ⟨w,hw⟩ => hr ⟨w.2,congrArg (fun p => (p.1.2,p.2.2)) hw⟩)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype U] [Fintype V]

def read (f : A ↪ U × C) : Instrument A C U where
  op t := Instrument.linear (fun v c => plant f v (t,c)) (by
    intro v w z
    funext c
    change plant f _ (t,c) = plant f _ (t,c) + z * plant f _ (t,c)
    by_cases h : (t,c) ∈ Set.range f
    · obtain ⟨a,ha⟩ := h
      rw [← ha,plant_in,plant_in,plant_in];rfl
    simp only [plant_out f _ _ h,mul_zero,add_zero])
  total v := by
    rw [← plant_mass f v,mass,Fintype.sum_prod_type];rfl

theorem read_both (f : A ↪ U × C) (g : B ↪ V × D) (v : Vec A B) (t : U × V) :
    (read f).both (read g) t v = branch f g v t := by
  funext z;exact (branch_eq _ _ _ _ _).symm

theorem branch_mass (f : A ↪ U × C) (g : B ↪ V × D) (v : Vec A B) :
    ∑ t,mass (branch f g v t) = mass v := by
  simpa only [read_both] using (read f).both_total (read g) v

def many (L : Type) (f : A ↪ U × Str I) : (L → A) ↪ (L → U) × Str (L × I) where
  toFun x := (fun l => (f (x l)).1,flat L I (fun l => (f (x l)).2))
  inj' := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := (flat L I).injective (congrArg Prod.snd h)
    exact funext fun i => f.injective (Prod.ext (congrFun h₁ i) (congrFun h₂ i))

variable [Fintype L]

omit [Fintype U] [Fintype A] in
theorem plant_many (f : A ↪ U × Str I) (v : L → A → ℂ) (t : L → U) (x : Str (L × I)) :
    plant (many L f) (fun a => ∏ i,v i (a i)) (t,x) =
      ∏ i,plant f (v i) (t i,(flat L I).symm x i) := by
  by_cases h : ∀ i,(t i,(flat L I).symm x i) ∈ Set.range f
  · choose a ha using h
    have he : many L f a = (t,x) := Prod.ext
      (funext fun i => congrArg Prod.fst (ha i))
      ((flat L I).eq_symm_apply.mp (funext fun i => congrArg Prod.snd (ha i)))
    rw [← he,plant_in]
    refine prod_congr rfl fun i _ => ?_
    rw [← ha i,plant_in]
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [prod_eq_zero (f := fun l => plant f (v l) (t l,(flat L I).symm x l)) (mem_univ i) (plant_out _ _ _ hi)]
  apply plant_out
  rintro ⟨a,ha⟩
  refine hi ⟨a i,?_⟩
  have he := congrArg (fun u : (L → U) × Str (L × I) => (u.1 i,(flat L I).symm u.2 i)) ha
  exact he

omit [Fintype A] [Fintype B] [Fintype U] [Fintype V] in
theorem branch_many (f : A ↪ U × Str I) (g : B ↪ V × Str I)
    (v : L → Vec A B) (t : L → U × V) :
    branch (many L f) (many L g) (bundle v) (zip L U V t) =
    block (fun i => branch f g (v i) (t i)) := by
  funext z
  rw [branch_eq]
  let w (i : L) (b : B) := plant f (fun a => v i (a,b)) ((t i).1,(flat L I).symm z.1 i)
  have h : (fun b => plant (many L f) (fun a => bundle v (a,b)) ((zip L U V t).1,z.1)) =
      fun b => ∏ i, w i (b i) := by
    funext b
    exact plant_many f (fun i a => v i (a,b i)) _ _
  rw [h,plant_many g w]
  simp only [block,branch_eq]
  rfl

end JointAreaLaws.Distill
