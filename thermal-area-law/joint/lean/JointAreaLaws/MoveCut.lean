import JointAreaLaws.Separate

/-! Reassemble the physical cut. Only sites outside the two correctly
classified exterior portions are fixed in a block. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs Matrix CkgGap Finset

variable {D d k : ℕ} {Λ : Box D d}

def reverseHalves (A U : Λ.Region) :
    Λ.Basis (A ∩ U) × Λ.Basis (U \ A) ≃ Λ.Basis U :=
  Λ.partition (by ext; simp; tauto) (disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp k).2 (mem_inter.mp h).1)

namespace Zones
variable (P : Λ.Zones k) (A : Λ.Region)

abbrev GoodL := Λ.Basis (A ∩ P.L)
abbrev GoodR := Λ.Basis (Aᶜ ∩ P.R)
abbrev BadL := Λ.Basis (A \ P.L)
abbrev BadR := Λ.Basis (Aᶜ \ P.R)
abbrev Bad := P.BadL A × P.BadR A
abbrev Old := Λ.Basis (P.L \ A) × Λ.Basis (P.R \ Aᶜ)

def encode (a : P.GoodL A) (b : P.GoodR A) (u : P.Bad A) : Λ.Config :=
  Λ.split A (Λ.halves P.L A (a,u.1), Λ.halves P.R Aᶜ (b,u.2))

def base (u : P.Bad A) := P.encode A (fun _ => 0) (fun _ => 0) u

theorem encode_bad (a : P.GoodL A) (b : P.GoodR A) (u : P.Bad A)
    (i : Λ.Point) (hl : i ∉ A ∩ P.L) (hr : i ∉ Aᶜ ∩ P.R) :
    P.encode A a b u i = P.base A u i := by
  unfold base encode
  by_cases hi : i ∈ A
  · have h : i ∈ A \ P.L := mem_sdiff.mpr ⟨hi,fun h => hl (mem_inter.mpr ⟨hi,h⟩)⟩
    rw [Λ.split_in _ _ _ hi,Λ.split_in _ _ _ hi,
      Λ.halves_snd _ _ _ _ ⟨i,h⟩,Λ.halves_snd _ _ _ _ ⟨i,h⟩]
  · have h : i ∈ Aᶜ \ P.R := mem_sdiff.mpr
      ⟨mem_compl.mpr hi,fun h => hr (mem_inter.mpr ⟨mem_compl.mpr hi,h⟩)⟩
    rw [Λ.split_out _ _ _ hi,Λ.split_out _ _ _ hi,
      Λ.halves_snd _ _ _ _ ⟨i,h⟩,Λ.halves_snd _ _ _ _ ⟨i,h⟩]

def old (u : P.Bad A) : P.Old A :=
  (fun i => P.base A u i.val,fun i => P.base A u i.val)

def mid (u : P.Bad A) : Layer P.slabs := fun _ i => P.base A u i.val

def exteriors := Equiv.prodCongr (Λ.reverseHalves A P.L) (Λ.reverseHalves Aᶜ P.R)

theorem encode_read (a : P.GoodL A) (b : P.GoodR A) (u : P.Bad A) :
    P.read (P.encode A a b u) =
      (P.exteriors A ((a,(P.old A u).1),(b,(P.old A u).2)), P.mid A u) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply (Λ.reverseHalves A P.L).symm.injective
    change _ = (Λ.reverseHalves A P.L).symm (Λ.reverseHalves A P.L _)
    rw [Equiv.symm_apply_apply]
    apply Prod.ext
    · funext i
      change P.encode A a b u i.val = a i
      rw [encode,Λ.split_in _ _ _ (mem_inter.mp i.property).1,Λ.halves_fst _ _ _ _ i]
    · funext i
      obtain ⟨hi,ha⟩ := mem_sdiff.mp i.property
      exact P.encode_bad A a b u i.val (fun h => ha (mem_inter.mp h).1)
        (fun h => by have := P.mem.mp hi; have := P.mem.mp (mem_inter.mp h).2; omega)
  · apply (Λ.reverseHalves Aᶜ P.R).symm.injective
    change _ = (Λ.reverseHalves Aᶜ P.R).symm (Λ.reverseHalves Aᶜ P.R _)
    rw [Equiv.symm_apply_apply]
    apply Prod.ext
    · funext i
      change P.encode A a b u i.val = b i
      have hi := mem_compl.mp (mem_inter.mp i.property).1
      rw [encode,Λ.split_out _ _ _ hi,Λ.halves_fst _ _ _ _ i]
    · funext i
      obtain ⟨hi,ha⟩ := mem_sdiff.mp i.property
      exact P.encode_bad A a b u i.val
        (fun h => by have := P.mem.mp hi; have := P.mem.mp (mem_inter.mp h).2; omega)
        (fun h => ha (mem_inter.mp h).1)
  · funext r i
    have e : P.level i.val = r.val+1 := P.mem.mp i.property
    exact P.encode_bad A a b u i.val
      (fun h => by have := P.mem.mp (mem_inter.mp h).2; omega)
      (fun h => by have := P.mem.mp (mem_inter.mp h).2; omega)

def cutEquiv := Equiv.prodCongr (Λ.halves P.L A) (Λ.halves P.R Aᶜ)

theorem matching_slice (X : Op Λ.Config) (u v : P.Bad A) :
    cutSlice ((Λ.across A X).submatrix (P.cutEquiv A) (P.cutEquiv A)) u v =
    cutSlice ((Net.block (X.submatrix P.pack P.pack) (P.mid A u) (P.mid A v)).submatrix
      (P.exteriors A) (P.exteriors A)) (P.old A u) (P.old A v) := by
  ext i j
  change X (P.encode A i.1 i.2 u) (P.encode A j.1 j.2 v) =
    X (P.pack (P.exteriors A _,P.mid A u)) (P.pack (P.exteriors A _,P.mid A v))
  rw [← P.encode_read A i.1 i.2 u,← P.encode_read A j.1 j.2 v]
  exact (congrArg₂ X (P.pack.apply_symm_apply _).symm (P.pack.apply_symm_apply _).symm)

theorem restore (X : Op Λ.Config) {x B : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (h : ∀ a b : Layer P.slabs, Cheap (1/x) (Net.block (X.submatrix P.pack P.pack) a b) B) :
    Cheap (1/x) (Λ.across A X) ((Fintype.card (P.Bad A) : ℝ)^2 * B) := by
  have he : Cheap (1/x) ((Λ.across A X).submatrix (P.cutEquiv A) (P.cutEquiv A))
      ((Fintype.card (P.Bad A) : ℝ)^2 * B) := by
    apply Cheap.restore hx
    intro u v
    rw [P.matching_slice A X u v]
    exact ((h _ _).relabel hx (Λ.reverseHalves A P.L) (Λ.reverseHalves Aᶜ P.R)).cutSlice
      hx hx' _ _
  have k := he.relabel hx (Λ.halves P.L A).symm (Λ.halves P.R Aᶜ).symm
  have e : ((Λ.across A X).submatrix (P.cutEquiv A) (P.cutEquiv A)).submatrix
      (P.cutEquiv A).symm (P.cutEquiv A).symm = Λ.across A X := by
    ext i j; simp
  rw [← e]
  exact k

def mistakes : ℕ := (A \ P.L).card + (Aᶜ \ P.R).card

theorem bad_card : Fintype.card (P.Bad A) ≤ d ^ P.mistakes A := by
  unfold Bad
  rw [Fintype.card_prod,mistakes,pow_add]
  exact Nat.mul_le_mul (Λ.basis_card _) (Λ.basis_card _)

theorem physical_cost {u : ℕ} (hu : 0 < u) (hk : k = 8*u) (E : Energy Λ.Config)
    {B : ℝ} (h : Net.LayerCost (E.relabel P.pack) B) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    Cheap (1/x) (Λ.across A (E.gibbs.eval (fun t => t^x)))
      (((d:ℝ)^P.mistakes A)^2 * (16*Real.exp (4*B*x/u/u))) := by
  refine (P.restore A _ hx (by linarith) (B := 16*Real.exp (4*B*x/u/u)) ?_).mono ?_
  · intro a b
    have he := h.block_cheap hu hk a b hx hx'
    rwa [Energy.relabel_gibbs, State.relabel_eval] at he
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast P.bad_card A) 2

end Zones
end JointAreaLaws.Box
