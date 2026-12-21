import JointAreaLaws.Cells.Expansion
import JointAreaLaws.Plane.Layout
import JointAreaLaws.Functional

/-! Work in the natural register basis while specifying the support
of each interaction on the grid. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {D d : ℕ} {Λ : Box D d} {X Y : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem ren_norm (e : X ≃ Y) (M : Op Y) : ‖renameOp e M‖ = ‖M‖ := by
  have he := sx_relabel 0 M e
  rw [sx_zero,sx_zero] at he;exact he

theorem ren_cancel (e : X ≃ Y) (M : Op Y) :
    renameOp e.symm (renameOp e M) = M := by
  ext x y;change M _ _ = _;rw [apply_symm_apply,apply_symm_apply]

theorem ren_inv (e : X ≃ Y) (M : Op X) :
    renameOp e (renameOp e.symm M) = M := ren_cancel e.symm M

variable (e : X ≃ Λ.Config)

def Acts (A : Λ.Region) (M : Op X) := Λ.Supported A (renameOp e.symm M)
def here (A : Λ.Region) : Op (Λ.Basis A) →⋆ₐ[ℂ] Op X := (renameOp e).comp (Λ.alg A)

theorem here_norm (A : Λ.Region) (M : Op (Λ.Basis A)) : ‖here e A M‖ = ‖M‖ :=
  (ren_norm e _).trans (Box.alg_norm _)

theorem here_acts (A : Λ.Region) (M : Op (Λ.Basis A)) : Acts e A (here e A M) := by
  change Λ.Supported A (renameOp e.symm (renameOp e _))
  rw [ren_cancel];exact ⟨M,rfl⟩

theorem acts_iff {A : Λ.Region} {M : Op X} :
    Acts e A M ↔ ∃ L, M = here e A L := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,(ren_inv e M).symm.trans (congrArg (renameOp e) h)⟩
  rintro ⟨L,rfl⟩;exact here_acts _ _ _

variable {e} {A B : Λ.Region} {M N : Op X}

theorem Acts.mono (h : Acts e A M) (g : A ⊆ B) : Acts e B M := Box.Supported.mono h g
theorem Acts.add (h : Acts e A M) (k : Acts e A N) : Acts e A (M+N) := by
  rw [Acts,map_add];exact Box.Supported.add h k
theorem Acts.sub (h : Acts e A M) (k : Acts e A N) : Acts e A (M-N) := by
  rw [Acts,map_sub];exact Box.Supported.sub h k
theorem Acts.mul (h : Acts e A M) (k : Acts e A N) : Acts e A (M*N) := by
  rw [Acts,map_mul];exact Box.Supported.mul h k
theorem Acts.star (h : Acts e A M) : Acts e A Mᴴ := by
  rw [Acts,embed_star];exact Box.Supported.star h
theorem Acts.smul (h : Acts e A M) (c : ℂ) : Acts e A (c • M) := by
  rw [Acts,map_smul];exact Box.Supported.smul h _
theorem Acts.one (e : X ≃ Λ.Config) (A : Λ.Region) : Acts e A 1 := by
  rw [Acts,map_one];exact Box.Supported.one _
theorem Acts.zero (e : X ≃ Λ.Config) (A : Λ.Region) : Acts e A 0 := by
  rw [Acts,map_zero];exact Box.Supported.zero _

theorem Acts.comm (h : Acts e A M) (k : Acts e B N) (g : Disjoint A B) : Commute M N := by
  have hh := Box.Supported.comm h k g
  rw [← map_mul,← map_mul] at hh
  exact Function.LeftInverse.injective (g := renameOp e) (ren_inv e) hh

theorem mono_acts (p : X → X) (a : X → ℂ)
    (hi : ∀ x y,Λ.Agree A (e x) (e y) → a x = a y ∧ Λ.Agree A (e (p x)) (e (p y)))
    (ho : ∀ x,Λ.Agree Aᶜ (e (p x)) (e x)) :
    Acts e A (Plane.mono p a) := mono_supported _ _ _ _ hi ho

theorem diag_acts (a : X → ℂ) (h : ∀ x y,Λ.Agree A (e x) (e y) → a x = a y) :
    Acts e A (diagonal a) :=
  mono_acts id a (fun _ _ hxy => ⟨h _ _ hxy,hxy⟩) (fun _ _ _ => rfl)

theorem by_entry
    (he : ∀ x y x' y',Λ.Agree A (e x) (e x') → Λ.Agree A (e y) (e y') →
        Λ.Agree Aᶜ (e x) (e y) → Λ.Agree Aᶜ (e x') (e y') → M x y = M x' y')
    (hz : ∀ x y,¬Λ.Agree Aᶜ (e x) (e y) → M x y = 0) : Acts e A M := by
  let t := (Λ.split A).trans e.symm
  let g (x : Λ.Basis A) := t (x,fun _ => 0)
  refine Box.supported_iff.mpr ⟨M.submatrix g g,?_⟩
  ext ⟨x,r⟩ ⟨y,s⟩
  change M (t (x,r)) (t (y,s)) = M (g x) (g y) * (1:Op (Λ.Basis Aᶜ)) r s
  have ht (x) : e (t x) = Λ.split A x := e.apply_symm_apply _
  by_cases hr : r = s
  · subst s;rw [one_apply_eq,mul_one]
    apply he <;> first | (simp [g,Box.agree_out,ht];done) | simp [g,Box.agree_iff,ht]
  rw [one_apply_ne hr,mul_zero]
  apply hz
  simp [Box.agree_out,ht,hr]

theorem Acts.stable (h : Acts e A M) {x y x' y' : X}
    (hx : Λ.Agree A (e x) (e x')) (hy : Λ.Agree A (e y) (e y'))
    (h₁ : Λ.Agree Aᶜ (e x) (e y)) (h₂ : Λ.Agree Aᶜ (e x') (e y')) :
    M x y = M x' y' := by
  obtain ⟨L,rfl⟩ := (acts_iff _).mp h
  change Λ.lift _ L _ _ = Λ.lift _ L _ _
  simp only [Box.lift,submatrix_apply,kroneckerMap_apply,Box.agree_iff.mp hx,
    Box.agree_iff.mp hy]
  rw [Box.agree_out.mp h₁,Box.agree_out.mp h₂,one_apply_eq,one_apply_eq]

theorem Acts.zero_off (h : Acts e A M) {x y : X} (h₁ : ¬Λ.Agree Aᶜ (e x) (e y)) :
    M x y = 0 := by
  obtain ⟨L,rfl⟩ := (acts_iff _).mp h
  change Λ.lift _ L _ _ = 0
  rw [Box.lift,submatrix_apply,kroneckerMap_apply,one_apply_ne (mt Box.agree_out.mpr h₁),mul_zero]

end JointAreaLaws.Cells
