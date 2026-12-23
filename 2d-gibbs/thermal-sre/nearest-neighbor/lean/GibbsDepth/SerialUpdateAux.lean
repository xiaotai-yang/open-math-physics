import GibbsDepth.ExecGeometryAux
import GibbsDepth.BlankSites
import GibbsDepth.SparseExpansion

/-!
# Tools for the serial global update (`SerialUpdate.lean`)

The abstract executor works on the spins `Site L ⊕ R`: the data on the torus and the registers `R`. Physically the
registers sit in a box whose data has been compressed by Lemma 40, so that the compressed data is blank there.

* `pairSwap f g`: the involution that exchanges the spins `f r` and `g r`. `regSwap f` exchanges the register `r` with
  the site `f r`, and `siteSwap f₁ f₂` exchanges two places of the registers on the torus.
* `Frame`: two disjoint boxes with compressions `C₁`, `C₂` and places `f₁`, `f₂` of the registers. `Frame.enc Ψ` is the
  physical form of an abstract vector `Ψ` in the mode where the registers are at the places `f₂`.
* `Frame.Impl Good d G`: a lattice circuit of depth `d` acts on the encoded vectors as `G` acts on the abstract ones.
  `Frame.implA`: free circuits that avoid the box `B₂`, exactly. `Frame.implB`: free circuits that avoid `B₁`, on
  vectors of low weight in both boxes. `Frame.switch`: the change of the mode.
* `reuseTree`: products of blocks that reuse the same work spins, with tests of the work on a binary tree of flags.
  `reuseTree_element`: the matrix element between blank work is the product of the matrix elements.
* `exists_step`: a block of a fixed operator, applied under the control of a property of the key.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace SerialUpdate

/-! ### Exchanges of two families of spins -/

section PairSwap
variable {α R : Type*}

open Classical in
/-- The function that exchanges `f r` and `g r` for all `r`. -/
def pairSwapFun (f g : R ↪ α) (a : α) : α :=
  if h : ∃ r, f r = a then g h.choose else if h' : ∃ r, g r = a then f h'.choose else a

variable {f g : R ↪ α}

theorem pairSwapFun_left (hfg : ∀ r r', f r ≠ g r') (r : R) : pairSwapFun f g (f r) = g r := by
  have h : ∃ r', f r' = f r := ⟨r, rfl⟩
  rw [pairSwapFun, dif_pos h, f.injective h.choose_spec]

theorem pairSwapFun_right (hfg : ∀ r r', f r ≠ g r') (r : R) : pairSwapFun f g (g r) = f r := by
  have h : ¬ ∃ r', f r' = g r := fun ⟨r', h⟩ => hfg r' r h
  have h' : ∃ r', g r' = g r := ⟨r, rfl⟩
  rw [pairSwapFun, dif_neg h, dif_pos h', g.injective h'.choose_spec]

theorem pairSwapFun_of {a : α} (hf : ∀ r, f r ≠ a) (hg : ∀ r, g r ≠ a) : pairSwapFun f g a = a := by
  rw [pairSwapFun, dif_neg fun ⟨r, h⟩ => hf r h, dif_neg fun ⟨r, h⟩ => hg r h]

theorem pairSwapFun_involutive (hfg : ∀ r r', f r ≠ g r') : Function.Involutive (pairSwapFun f g) := by
  intro a
  by_cases hf : ∃ r, f r = a
  · obtain ⟨r, rfl⟩ := hf
    rw [pairSwapFun_left hfg, pairSwapFun_right hfg]
  · by_cases hg : ∃ r, g r = a
    · obtain ⟨r, rfl⟩ := hg
      rw [pairSwapFun_right hfg, pairSwapFun_left hfg]
    · push Not at hf hg
      rw [pairSwapFun_of hf hg, pairSwapFun_of hf hg]

/-- **Exchange of two families of spins.** The involution that exchanges `f r` and `g r` for all `r`. -/
def pairSwap (f g : R ↪ α) (hfg : ∀ r r', f r ≠ g r') : Equiv.Perm α :=
  Function.Involutive.toPerm _ (pairSwapFun_involutive hfg)

theorem pairSwap_left (hfg : ∀ r r', f r ≠ g r') (r : R) : pairSwap f g hfg (f r) = g r :=
  pairSwapFun_left hfg r

theorem pairSwap_right (hfg : ∀ r r', f r ≠ g r') (r : R) : pairSwap f g hfg (g r) = f r :=
  pairSwapFun_right hfg r

theorem pairSwap_of (hfg : ∀ r r', f r ≠ g r') {a : α} (hf : ∀ r, f r ≠ a) (hg : ∀ r, g r ≠ a) :
    pairSwap f g hfg a = a :=
  pairSwapFun_of hf hg

theorem pairSwap_symm (hfg : ∀ r r', f r ≠ g r') : (pairSwap f g hfg).symm = pairSwap f g hfg :=
  Equiv.ext fun a => by
    rw [Equiv.symm_apply_eq]
    exact (pairSwapFun_involutive hfg a).symm

theorem pairSwap_pairSwap (hfg : ∀ r r', f r ≠ g r') (a : α) : pairSwap f g hfg (pairSwap f g hfg a) = a :=
  pairSwapFun_involutive hfg a

/-- Spins that are neither of the form `f r` nor `g r` are fixed. -/
theorem pairSwap_eq_self_iff (hfg : ∀ r r', f r ≠ g r') {a : α} :
    pairSwap f g hfg a = a ↔ (∀ r, f r ≠ a) ∧ ∀ r, g r ≠ a := by
  refine ⟨fun h => ⟨fun r hr => ?_, fun r hr => ?_⟩, fun h => pairSwap_of hfg h.1 h.2⟩
  · subst hr
    rw [pairSwap_left] at h
    exact hfg r r h.symm
  · subst hr
    rw [pairSwap_right] at h
    exact hfg r r h
end PairSwap

/-! ### The registers on the torus -/

section Places
variable {L : ℕ} {R : Type*}

/-- The involution of `Site L ⊕ R` that exchanges the register `r` with the site `f r`. -/
def regSwap (f : R ↪ Site L) : Equiv.Perm (Site L ⊕ R) :=
  pairSwap (f.trans Function.Embedding.inl) Function.Embedding.inr fun _ _ h => by cases h

theorem regSwap_inr (f : R ↪ Site L) (r : R) : regSwap f (Sum.inr r) = Sum.inl (f r) :=
  pairSwap_right _ r

theorem regSwap_inl_self (f : R ↪ Site L) (r : R) : regSwap f (Sum.inl (f r)) = Sum.inr r :=
  pairSwap_left _ r

theorem regSwap_inl (f : R ↪ Site L) {x : Site L} (hx : ∀ r, f r ≠ x) : regSwap f (Sum.inl x) = Sum.inl x :=
  pairSwap_of _ (fun r h => hx r (Sum.inl_injective h)) fun _ h => by cases h

theorem regSwap_regSwap (f : R ↪ Site L) (a : Site L ⊕ R) : regSwap f (regSwap f a) = a :=
  pairSwap_pairSwap _ a

theorem regSwap_symm (f : R ↪ Site L) : (regSwap f).symm = regSwap f := pairSwap_symm _

/-- The involution of the torus that exchanges the places `f₁ r` and `f₂ r` of the registers. -/
def siteSwap (f₁ f₂ : R ↪ Site L) (h : ∀ r r', f₁ r ≠ f₂ r') : Equiv.Perm (Site L) := pairSwap f₁ f₂ h

/-- Moving the registers from the places `f₂` to the places `f₁` on the torus is the same as taking them out
at `f₂` and putting them in at `f₁`. -/
theorem sumCongr_siteSwap_mul (f₁ f₂ : R ↪ Site L) (h : ∀ r r', f₁ r ≠ f₂ r') :
    Equiv.sumCongr (siteSwap f₁ f₂ h) (Equiv.refl R) * regSwap f₂ =
      regSwap f₁ * Equiv.sumCongr (siteSwap f₁ f₂ h) (Equiv.refl R) := by
  ext a
  simp only [Equiv.Perm.mul_apply]
  rcases a with x | r
  · by_cases h₂ : ∃ r, f₂ r = x
    · obtain ⟨r, rfl⟩ := h₂
      rw [regSwap_inl_self, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCongr_apply, Sum.map_inl, siteSwap,
        pairSwap_right, regSwap_inl_self]
      rfl
    · push Not at h₂
      by_cases h₁ : ∃ r, f₁ r = x
      · obtain ⟨r, rfl⟩ := h₁
        rw [regSwap_inl _ h₂]
        simp only [Equiv.sumCongr_apply, Sum.map_inl]
        rw [siteSwap, pairSwap_left, regSwap_inl _ fun r' hr' => h r' r hr']
      · push Not at h₁
        rw [regSwap_inl _ h₂]
        simp only [Equiv.sumCongr_apply, Sum.map_inl]
        rw [siteSwap, pairSwap_of _ h₁ h₂, regSwap_inl _ h₁]
  · rw [regSwap_inr, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCongr_apply, Sum.map_inr, siteSwap,
      pairSwap_right, Equiv.refl_apply, regSwap_inr]

end Places

/-! ### Permutations of the spins -/

section PermOps
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- A permutation that fixes all spins of the support of `A` commutes with `A`. -/
theorem permOp_comm_of_fix {π : Equiv.Perm V} {Z : Finset V} {A : Op V q} (hπ : ∀ x ∈ Z, π x = x)
    (hA : SupportedOn Z A) : permOp π * A = A * permOp π := by
  have hπ' : ∀ x ∈ Z, π.symm x = x := fun x hx => by
    rw [Equiv.symm_apply_eq, hπ x hx]
  have hoff : ∀ y, y ∉ Z → π y ∉ Z := fun y hy hy' => hy (by
    have := hπ _ hy'
    rwa [π.injective this] at hy')
  have hoff' : ∀ y, y ∉ Z → π.symm y ∉ Z := fun y hy hy' => hy (by
    have := hπ' _ hy'
    rwa [π.symm.injective this] at hy')
  ext w w'
  rw [permOp_mul_apply, mul_apply, sum_eq_single (w' ∘ π.symm)]
  · rw [permOp_apply, if_pos (by funext x; simp), mul_one]
    have hiff : AgreeOff Z (w ∘ π) w' ↔ AgreeOff Z w (w' ∘ π.symm) := by
      constructor
      · intro H x hx
        have := H (π.symm x) (hoff' x hx)
        simpa using this
      · intro H y hy
        have := H (π y) (hoff y hy)
        simpa using this
    by_cases h1 : AgreeOff Z (w ∘ π) w'
    · exact hA.same _ _ _ _ h1 (hiff.mp h1) (fun x hx => by simp [hπ x hx])
        fun x hx => by simp [hπ' x hx]
    · rw [hA.zero _ _ h1, hA.zero _ _ fun h2 => h1 (hiff.mpr h2)]
  · intro v _ hv
    rw [permOp_apply, if_neg, mul_zero]
    rintro rfl
    exact hv (by funext x; simp)
  · exact fun h => absurd (mem_univ _) h

/-- A permutation that moves only blank spins does nothing. -/
theorem permOp_mulVec_eq_self [NeZero q] {π : Equiv.Perm V} {M : Finset V} (hπ : ∀ x, x ∉ M → π x = x)
    {v : Word V q → ℂ} (hv : ∀ w, v w ≠ 0 → ∀ x ∈ M, w x = 0) : permOp π *ᵥ v = v := by
  have hin : ∀ x ∈ M, π x ∈ M := fun x hx => by
    by_contra h
    have := hπ _ h
    rw [π.injective this] at h
    exact h hx
  have hin' : ∀ x ∈ M, π.symm x ∈ M := fun x hx => by
    by_contra h
    have := hπ _ h
    rw [Equiv.apply_symm_apply] at this
    rw [← this] at h
    exact h hx
  funext w
  rw [permOp_mulVec]
  by_cases hw : ∀ x ∈ M, w x = 0
  · congr 1
    funext x
    by_cases hx : x ∈ M
    · rw [Function.comp_apply, hw _ (hin x hx), hw x hx]
    · rw [Function.comp_apply, hπ x hx]
  · push Not at hw
    obtain ⟨x, hx, hwx⟩ := hw
    rw [show v w = 0 by by_contra h; exact hwx (hv w h x hx)]
    by_contra h
    have := hv _ h (π.symm x) (hin' x hx)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact hwx this

/-- The test of blank letters moves along a permutation. -/
theorem letterProj_mul_permOp [NeZero q] (π : Equiv.Perm V) (S : Finset V) :
    letterProj S (0 : Word V q) * permOp π = permOp π * letterProj (S.map π.symm.toEmbedding) 0 := by
  have key (w : Word V q) : AgreeOn S w 0 ↔ AgreeOn (S.map π.symm.toEmbedding) (w ∘ π) 0 := by
    constructor
    · intro h1 x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      simpa using h1 y hy
    · intro h2 y hy
      have := h2 (π.symm y) (mem_map_of_mem _ hy)
      simpa using this
  ext w w'
  rw [permOp_mul_apply, letterProj, letterProj, diagonal_mul, diagonal_apply, permOp_apply]
  by_cases h1 : w ∘ π = w'
  · subst h1
    rw [if_pos rfl, if_pos rfl, mul_one]
    exact if_congr (key w) rfl rfl
  · rw [if_neg h1, if_neg h1, mul_zero]

/-- A permutation of the sites of the torus, with the registers as spectators. -/
theorem extendOp_inl_permOp {L : ℕ} [NeZero L] {R : Type*} [Fintype R] [DecidableEq R]
    (τ : Equiv.Perm (Site L)) :
    extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) (permOp τ : Op (Site L) q) =
      permOp (Equiv.sumCongr τ (Equiv.refl R)) := by
  ext i j
  rw [extendOp_apply, permOp_apply, permOp_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => funext fun y => ?_, fun h => ⟨fun y hy => ?_, funext fun x => ?_⟩⟩ rfl rfl
  · rcases y with x | r
    · exact congrFun h2 x
    · exact h1 (Sum.inr r) (by simp)
  · rcases y with x | r
    · exact absurd (mem_map_of_mem _ (mem_univ x)) hy
    · rw [← h]; rfl
  · rw [← h]; rfl

/-- The entries of an operator with a support vanish off the words that agree off the support. -/
theorem exists_of_mulVec_ne_zero {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) {Ψ : Word V q → ℂ}
    {u : Word V q} (h : (A *ᵥ Ψ) u ≠ 0) : ∃ u', Ψ u' ≠ 0 ∧ AgreeOff Z u u' := by
  rw [mulVec, dotProduct] at h
  obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u', right_ne_zero_of_mul hu', by_contra fun h' => left_ne_zero_of_mul hu' (hA.zero u u' h')⟩

end PermOps

/-! ### Vectors with blank registers, and low weight -/

section Lift
variable {L q : ℕ} [NeZero L] [NeZero q] {R : Type*} [Fintype R] [DecidableEq R]

/-- A vector on the torus with blank registers. -/
def lift (φ : Word (Site L) q → ℂ) : Word (Site L ⊕ R) q → ℂ :=
  (addWord (Function.Embedding.inl : Site L ↪ Site L ⊕ R) 0) *ᵥ φ

theorem lift_apply (φ : Word (Site L) q → ℂ) (u : Word (Site L ⊕ R) q) :
    (lift φ : Word (Site L ⊕ R) q → ℂ) u =
      if (fun r => u (Sum.inr r)) = 0 then φ (fun x => u (Sum.inl x)) else 0 := by
  rw [lift, mulVec, dotProduct]
  simp only [addWord, submatrix_apply, id, fillWord_inl, one_apply, ite_mul, one_mul, zero_mul]
  by_cases h : (fun r => u (Sum.inr r)) = 0
  · rw [if_pos h, sum_eq_single fun x => u (Sum.inl x)]
    · rw [if_pos]
      funext y
      rcases y with x | r
      · rfl
      · exact congrFun h r
    · intro v _ hv
      refine if_neg fun h' => hv ?_
      funext x
      rw [h']; rfl
    · exact fun h => absurd (mem_univ _) h
  · rw [if_neg h]
    refine sum_eq_zero fun v _ => if_neg fun h' => h ?_
    funext r
    rw [h']; rfl

theorem extendOp_inl_mulVec_lift (W : Op (Site L) q) (φ : Word (Site L) q → ℂ) :
    extendOp Function.Embedding.inl W *ᵥ (lift φ : Word (Site L ⊕ R) q → ℂ) = lift (W *ᵥ φ) := by
  rw [lift, lift, mulVec_mulVec, extendOp_mul_addWord, ← mulVec_mulVec]

theorem lift_injective : Function.Injective (lift : (Word (Site L) q → ℂ) → Word (Site L ⊕ R) q → ℂ) := by
  intro φ φ' h
  funext w
  have := congrFun h (Sum.elim w 0)
  have h0 : (fun r => (Sum.elim w 0 : Word (Site L ⊕ R) q) (Sum.inr r)) = 0 := rfl
  rwa [lift_apply, lift_apply, if_pos h0, if_pos h0] at this

theorem lift_single_zero : (lift (Pi.single 0 1) : Word (Site L ⊕ R) q → ℂ) = Pi.single 0 1 := by
  funext u
  rw [lift_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : (fun r => u (Sum.inr r)) = 0
  · rw [if_pos h]
    refine if_congr ⟨fun h' => funext fun y => ?_, fun h' => funext fun x => by rw [h']; rfl⟩ rfl rfl
    rcases y with x | r
    · exact congrFun h' x
    · exact congrFun h r
  · rw [if_neg h, if_neg]
    rintro rfl
    exact h rfl

/-- The circuit `C` clears the letters on `Y` of every vector with at most `θ` nonzero letters in `B`. This is
the conclusion of Lemma 40 (`blank_sites_prescribed`). -/
def Clears (C : Op (Site L) q) (B Y : Finset (Site L)) (θ : ℝ) : Prop :=
  ∀ ψ : Word (Site L) q → ℂ, (∀ w, ψ w ≠ 0 → (#{x ∈ B | w x ≠ 0} : ℝ) ≤ θ) →
    ∀ v, (C *ᵥ ψ) v ≠ 0 → ∀ y ∈ Y, v y = 0

/-- All words of the vector have at most `θ` nonzero letters at the sites of `B`. -/
def LowWeight (B : Finset (Site L)) (θ : ℝ) (Ψ : Word (Site L ⊕ R) q → ℂ) : Prop :=
  ∀ u, Ψ u ≠ 0 → (#{x ∈ B | u (Sum.inl x) ≠ 0} : ℝ) ≤ θ

/-- The compression clears its sites on every slice of the registers. -/
theorem Clears.lift {C : Op (Site L) q} {B Y : Finset (Site L)} {θ : ℝ} (h : Clears C B Y θ)
    {Ψ : Word (Site L ⊕ R) q → ℂ} (hΨ : LowWeight B θ Ψ) :
    ∀ u, (extendOp Function.Embedding.inl C *ᵥ Ψ) u ≠ 0 → ∀ y ∈ Y, u (Sum.inl y) = 0 := by
  intro u hu
  -- the slice of `Ψ` at the registers of `u`
  set ψ : Word (Site L) q → ℂ := fun w => Ψ (Sum.elim w fun r => u (Sum.inr r)) with hψ
  have e : (extendOp Function.Embedding.inl C *ᵥ Ψ) u = (C *ᵥ ψ) fun x => u (Sum.inl x) := by
    rw [mulVec, dotProduct, KeyPreparation.sum_word, mulVec, dotProduct]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single fun r => u (Sum.inr r)]
    · rw [extendOp_apply, if_pos]
      · rfl
      · intro y hy
        rcases y with x | r
        · exact absurd (mem_map_of_mem _ (mem_univ x)) hy
        · rfl
    · intro b _ hb
      rw [extendOp_apply, if_neg, zero_mul]
      intro H
      exact hb (funext fun r => (H (Sum.inr r) (by simp)).symm)
    · exact fun h => absurd (mem_univ _) h
  rw [e] at hu
  refine fun y hy => h ψ (fun w hw => ?_) _ hu y hy
  exact hΨ _ hw

/-- Operators that do not act on the box keep the weight in the box. -/
theorem LowWeight.mulVec {B : Finset (Site L)} {θ : ℝ} {Ψ : Word (Site L ⊕ R) q → ℂ} (h : LowWeight B θ Ψ)
    {Z : Finset (Site L ⊕ R)} {A : Op (Site L ⊕ R) q} (hA : SupportedOn Z A) (hZ : Disjoint Z (B.map Function.Embedding.inl)) :
    LowWeight B θ (A *ᵥ Ψ) := by
  intro u hu
  obtain ⟨u', hu', hagree⟩ := exists_of_mulVec_ne_zero hA hu
  have e : ({x ∈ B | u (Sum.inl x) ≠ 0} : Finset (Site L)) = {x ∈ B | u' (Sum.inl x) ≠ 0} :=
    filter_congr fun x hx => by
      rw [hagree (Sum.inl x) fun h => disjoint_left.mp hZ h (mem_map_of_mem _ hx)]
  rw [e]
  exact h u' hu'

theorem LowWeight.of_letterProj {B : Finset (Site L)} {θ : ℝ} {Ψ : Word (Site L ⊕ R) q → ℂ}
    (h : LowWeight B θ Ψ) (S : Finset (Site L ⊕ R)) : LowWeight B θ (letterProj S 0 *ᵥ Ψ) := by
  intro u hu
  rw [letterProj, mulVec_diagonal] at hu
  exact h u (right_ne_zero_of_mul hu)

theorem lowWeight_lift_iff {B : Finset (Site L)} {θ : ℝ} {φ : Word (Site L) q → ℂ} :
    LowWeight B θ (lift φ : Word (Site L ⊕ R) q → ℂ) ↔ ∀ w, φ w ≠ 0 → (#{x ∈ B | w x ≠ 0} : ℝ) ≤ θ := by
  constructor
  · intro h w hw
    have h0 : (fun r => (Sum.elim w 0 : Word (Site L ⊕ R) q) (Sum.inr r)) = 0 := rfl
    have := h (Sum.elim w 0) (by rwa [lift_apply, if_pos h0])
    exact this
  · intro h u hu
    rw [lift_apply] at hu
    split_ifs at hu with h1
    · exact h _ hu
    · exact absurd rfl hu

end Lift

/-! ### Two modes of the registers -/

section Frame
variable {L q : ℕ} [NeZero L] [NeZero q] {R : Type*} [Fintype R] [DecidableEq R]

/-- **Two places of the registers.** The registers sit at the places `f₁ r ∈ Y₁ ⊆ B₁` or `f₂ r ∈ Y₂ ⊆ B₂` of two
disjoint boxes. The circuit `Cᵢ` of depth `c` acts on `Bᵢ` and clears `Yᵢ` on all vectors with at most `θ` nonzero
letters in `Bᵢ` (Lemma 40). -/
structure Frame (L q : ℕ) [NeZero L] [NeZero q] (R : Type*) [Fintype R] [DecidableEq R] where
  B₁ : Finset (Site L)
  B₂ : Finset (Site L)
  Y₁ : Finset (Site L)
  Y₂ : Finset (Site L)
  f₁ : R ↪ Site L
  f₂ : R ↪ Site L
  C₁ : Op (Site L) q
  C₂ : Op (Site L) q
  c : ℕ
  θ : ℝ
  mem₁ : ∀ r, f₁ r ∈ Y₁
  mem₂ : ∀ r, f₂ r ∈ Y₂
  sub₁ : Y₁ ⊆ B₁
  sub₂ : Y₂ ⊆ B₂
  disj : Disjoint B₁ B₂
  depth₁ : DepthOn B₁ c C₁
  depth₂ : DepthOn B₂ c C₂
  clears₁ : Clears C₁ B₁ Y₁ θ
  clears₂ : Clears C₂ B₂ Y₂ θ

namespace Frame
variable (F : Frame L q R)

/-- The frame with the two boxes exchanged. -/
def swap : Frame L q R where
  B₁ := F.B₂
  B₂ := F.B₁
  Y₁ := F.Y₂
  Y₂ := F.Y₁
  f₁ := F.f₂
  f₂ := F.f₁
  C₁ := F.C₂
  C₂ := F.C₁
  c := F.c
  θ := F.θ
  mem₁ := F.mem₂
  mem₂ := F.mem₁
  sub₁ := F.sub₂
  sub₂ := F.sub₁
  disj := F.disj.symm
  depth₁ := F.depth₂
  depth₂ := F.depth₁
  clears₁ := F.clears₂
  clears₂ := F.clears₁

theorem places_ne (r r' : R) : F.f₁ r ≠ F.f₂ r' := fun h =>
  disjoint_left.mp F.disj (F.sub₁ (F.mem₁ r)) (h ▸ F.sub₂ (F.mem₂ r'))

theorem f₂_notMem_B₁ (r : R) : F.f₂ r ∉ F.B₁ := fun h => disjoint_left.mp F.disj h (F.sub₂ (F.mem₂ r))

/-- The encoding of an abstract vector: the data of `B₂` is compressed, and the registers are at the places `f₂`. -/
def enc (Ψ : Word (Site L ⊕ R) q → ℂ) : Word (Site L ⊕ R) q → ℂ :=
  permOp (regSwap F.f₂) *ᵥ (extendOp Function.Embedding.inl F.C₂ *ᵥ Ψ)

/-- Low weight in both boxes. -/
def LW (Ψ : Word (Site L ⊕ R) q → ℂ) : Prop := LowWeight F.B₁ F.θ Ψ ∧ LowWeight F.B₂ F.θ Ψ

/-- **Implementations.** A lattice circuit of depth `d` acts on the encoded vectors with the property `Good` as `G`
acts on the abstract vectors. -/
def Impl (Good : (Word (Site L ⊕ R) q → ℂ) → Prop) (d : ℕ) (G : Op (Site L ⊕ R) q) : Prop :=
  ∃ W : Op (Site L) q, HasDepth d W ∧
    ∀ Ψ, Good Ψ → extendOp Function.Embedding.inl W *ᵥ F.enc Ψ = F.enc (G *ᵥ Ψ)

variable {F}

theorem Impl.mono {Good Good' : (Word (Site L ⊕ R) q → ℂ) → Prop} {d d' : ℕ} {G : Op (Site L ⊕ R) q}
    (h : F.Impl Good d G) (hd : d ≤ d') (hG : ∀ Ψ, Good' Ψ → Good Ψ) : F.Impl Good' d' G := by
  obtain ⟨W, hW, h⟩ := h
  exact ⟨W, ((depthOn_univ.mpr hW).mono_depth hd).hasDepth, fun Ψ hΨ => h Ψ (hG Ψ hΨ)⟩

theorem impl_one (Good : (Word (Site L ⊕ R) q → ℂ) → Prop) : F.Impl Good 0 1 :=
  ⟨1, (DepthOn.one univ 0).hasDepth, fun Ψ _ => by rw [map_one, one_mulVec, one_mulVec]⟩

/-- **Products.** The right factor must keep the property `Good`. -/
theorem Impl.mul {Good : (Word (Site L ⊕ R) q → ℂ) → Prop} {d₁ d₂ : ℕ} {G₁ G₂ : Op (Site L ⊕ R) q}
    (h₁ : F.Impl Good d₁ G₁) (h₂ : F.Impl Good d₂ G₂) (hp : ∀ Ψ, Good Ψ → Good (G₂ *ᵥ Ψ)) :
    F.Impl Good (d₁ + d₂) (G₁ * G₂) := by
  obtain ⟨W₁, hW₁, h₁⟩ := h₁
  obtain ⟨W₂, hW₂, h₂⟩ := h₂
  refine ⟨W₁ * W₂, ((depthOn_univ.mpr hW₁).mul (depthOn_univ.mpr hW₂)).hasDepth, fun Ψ hΨ => ?_⟩
  rw [map_mul, ← mulVec_mulVec, h₂ Ψ hΨ, h₁ _ (hp Ψ hΨ), mulVec_mulVec]

/-- A free circuit on the sites of the torus is a lattice circuit of depth `8 L + 2` per layer. -/
theorem hasDepth_of_free {Γ : Finset (Site L)} {d : ℕ} {W : Op (Site L) q} (h : FreeDepthOn Γ d W) :
    HasDepth (d * (8 * L + 2)) W := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 := FreeDepthOn.depthOn_box (a := 0) (b := 0) le_rfl le_rfl hL hL
    (h.mono_region (by rw [box_eq_univ]; exact subset_univ Γ))
  rw [box_eq_univ] at h1
  exact (h1.mono_depth (by ring_nf; exact le_rfl)).hasDepth

/-- **Mode A.** A free circuit on the abstract spins that does not meet the box `B₂` is implemented exactly, with
the registers at the places `f₂`. -/
theorem implA (Good : (Word (Site L ⊕ R) q → ℂ) → Prop) {Γ : Finset (Site L ⊕ R)} {d : ℕ}
    {G : Op (Site L ⊕ R) q} (hG : FreeDepthOn Γ d G) (hΓ : Disjoint Γ (F.B₂.map Function.Embedding.inl)) :
    F.Impl Good (d * (8 * L + 2)) G := by
  set σ := regSwap F.f₂ with hσ
  -- the circuit moved along the exchange lies on the torus
  set Γ' : Finset (Site L) := univ.filter fun x => Sum.inl x ∈ Γ.map σ.toEmbedding with hΓ'
  have hmap : Γ.map σ.toEmbedding = Γ'.map Function.Embedding.inl := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      rcases z with x | r
      · have hx : ∀ r, F.f₂ r ≠ x := fun r hr => disjoint_left.mp hΓ hz
          (mem_map_of_mem _ (hr ▸ F.sub₂ (F.mem₂ r)))
        have e : σ.toEmbedding (Sum.inl x) = Sum.inl x := regSwap_inl _ hx
        rw [e]
        refine mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [← e]
        exact mem_map_of_mem _ hz
      · have e : σ.toEmbedding (Sum.inr r) = Sum.inl (F.f₂ r) := regSwap_inr _ r
        rw [e]
        refine mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [← e]
        exact mem_map_of_mem _ hz
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
  have hG' := hG.extend σ.toEmbedding
  rw [hmap] at hG'
  obtain ⟨W, -, hW⟩ := exists_extendOp Function.Embedding.inl hG'.supportedOn
  rw [← hW] at hG'
  refine ⟨W, hasDepth_of_free hG'.of_extend, fun Ψ _ => ?_⟩
  have hconj : extendOp σ.toEmbedding G = permOp σ * G * (permOp σ)ᴴ := by
    have h := ExecGeometry.permOp_conj_extendOp (q := q) (Function.Embedding.refl (Site L ⊕ R)) σ G
    rw [extendOp_refl] at h
    rw [h]
    rfl
  have hcomm : G * extendOp Function.Embedding.inl F.C₂ = extendOp Function.Embedding.inl F.C₂ * G :=
    hG.supportedOn.mul_comm (supportedOn_extendOp _ F.depth₂.supportedOn) hΓ
  rw [hW, hconj, enc, enc]
  calc (permOp σ * G * (permOp σ)ᴴ) *ᵥ (permOp σ *ᵥ (extendOp Function.Embedding.inl F.C₂ *ᵥ Ψ))
      = (permOp σ * G * ((permOp σ)ᴴ * permOp σ)) *ᵥ (extendOp Function.Embedding.inl F.C₂ *ᵥ Ψ) := by
        rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = permOp σ *ᵥ ((G * extendOp Function.Embedding.inl F.C₂) *ᵥ Ψ) := by
        rw [ExecGeometry.permOp_star_mul, Matrix.mul_one, mulVec_mulVec, mulVec_mulVec]
        simp only [Matrix.mul_assoc]
    _ = permOp σ *ᵥ (extendOp Function.Embedding.inl F.C₂ *ᵥ (G *ᵥ Ψ)) := by
        rw [hcomm]; simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **Change of the mode.** On vectors of low weight in both boxes, the circuit that compresses `B₁`, moves the
registers from `f₂` to `f₁`, and uncompresses `B₂` changes the encoding. -/
theorem switch {Ψ : Word (Site L ⊕ R) q → ℂ} (hΨ : F.LW Ψ) :
    extendOp Function.Embedding.inl (F.C₂ᴴ * permOp (siteSwap F.f₁ F.f₂ F.places_ne) * F.C₁) *ᵥ F.enc Ψ =
      F.swap.enc Ψ := by
  set τ := siteSwap F.f₁ F.f₂ F.places_ne with hτ
  set Pm : Equiv.Perm (Site L ⊕ R) := Equiv.sumCongr τ (Equiv.refl R) with hPm
  set σ₁ := regSwap F.f₁ with hσ₁
  set σ₂ := regSwap F.f₂ with hσ₂
  set C₁ := extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.C₁ with hC₁
  set C₂ := extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.C₂ with hC₂
  have hs₁ : SupportedOn (F.B₁.map Function.Embedding.inl) C₁ := supportedOn_extendOp _ F.depth₁.supportedOn
  have hs₂ : SupportedOn (F.B₂.map Function.Embedding.inl) C₂ := supportedOn_extendOp _ F.depth₂.supportedOn
  have hd : Disjoint (F.B₁.map (Function.Embedding.inl : Site L ↪ Site L ⊕ R))
      (F.B₂.map Function.Embedding.inl) := (disjoint_map _).mpr F.disj
  have hu₂ : C₂ᴴ * C₂ = 1 := by
    have := extendOp_unitary (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.depth₂.unitary
    exact (Unitary.mem_iff.mp this).1
  -- (a) the exchange at `f₂` does not see `B₁`
  have ha : C₁ * permOp σ₂ = permOp σ₂ * C₁ := by
    refine (permOp_comm_of_fix (fun y hy => ?_) hs₁).symm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact regSwap_inl _ fun r hr => F.f₂_notMem_B₁ r (hr ▸ hx)
  -- (b) the change of the places
  have hb : permOp Pm * permOp σ₂ = (permOp σ₁ * permOp Pm : Op (Site L ⊕ R) q) := by
    rw [← permOp_mul, ← permOp_mul, hPm, hτ, sumCongr_siteSwap_mul]
  -- (c) the places are blank after both compressions
  have hc : permOp Pm *ᵥ (C₁ *ᵥ (C₂ *ᵥ Ψ)) = C₁ *ᵥ (C₂ *ᵥ Ψ) := by
    refine permOp_mulVec_eq_self (M := (F.Y₁ ∪ F.Y₂).map Function.Embedding.inl) (fun y hy => ?_) ?_
    · rcases y with x | r
      · have hx1 : ∀ r, F.f₁ r ≠ x := fun r hr => hy (mem_map_of_mem _ (mem_union_left _ (hr ▸ F.mem₁ r)))
        have hx2 : ∀ r, F.f₂ r ≠ x := fun r hr => hy (mem_map_of_mem _ (mem_union_right _ (hr ▸ F.mem₂ r)))
        change Sum.map τ id (Sum.inl x) = Sum.inl x
        rw [Sum.map_inl, hτ, siteSwap, pairSwap_of _ hx1 hx2]
      · rfl
    · have h2 := F.clears₂.lift hΨ.2
      have hw : LowWeight F.B₁ F.θ (C₂ *ᵥ Ψ) := hΨ.1.mulVec hs₂ hd.symm
      have h1 := F.clears₁.lift hw
      intro u hu y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      rcases mem_union.mp hx with hx | hx
      · exact h1 u hu x hx
      · obtain ⟨u', hu', hag⟩ := exists_of_mulVec_ne_zero hs₁ hu
        change u (Sum.inl x) = 0
        rw [hag (Sum.inl x) fun h => disjoint_left.mp hd h (mem_map_of_mem _ (F.sub₂ hx))]
        exact h2 u' hu' x hx
  -- (d) the exchange at `f₁` does not see `B₂`
  have hd' : C₂ᴴ * permOp σ₁ = permOp σ₁ * C₂ᴴ := by
    refine (permOp_comm_of_fix (fun y hy => ?_) hs₂.conjTranspose).symm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact regSwap_inl _ fun r hr => disjoint_left.mp F.disj (F.sub₁ (F.mem₁ r)) (hr ▸ hx)
  -- (e) the two compressions commute
  have he : C₂ᴴ * C₁ * C₂ = C₁ := by
    rw [Matrix.mul_assoc, ← hs₂.mul_comm hs₁ hd.symm, ← Matrix.mul_assoc, hu₂, Matrix.one_mul]
  have hext : extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R)
      (F.C₂ᴴ * permOp τ * F.C₁) = C₂ᴴ * permOp Pm * C₁ := by
    rw [map_mul, map_mul, extendOp_star, extendOp_inl_permOp]
  rw [hext]
  change _ = permOp σ₁ *ᵥ (C₁ *ᵥ Ψ)
  calc (C₂ᴴ * permOp Pm * C₁) *ᵥ F.enc Ψ = (C₂ᴴ * permOp Pm * (C₁ * permOp σ₂)) *ᵥ (C₂ *ᵥ Ψ) := by
        rw [enc, mulVec_mulVec, Matrix.mul_assoc (C₂ᴴ * permOp Pm)]
    _ = (C₂ᴴ * (permOp Pm * permOp σ₂)) *ᵥ (C₁ *ᵥ (C₂ *ᵥ Ψ)) := by
        rw [ha]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (C₂ᴴ * permOp σ₁) *ᵥ (permOp Pm *ᵥ (C₁ *ᵥ (C₂ *ᵥ Ψ))) := by
        rw [hb]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = permOp σ₁ *ᵥ ((C₂ᴴ * C₁ * C₂) *ᵥ Ψ) := by
        rw [hc, hd']; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = permOp σ₁ *ᵥ (C₁ *ᵥ Ψ) := by rw [he]

/-- The switch circuit has depth `2 c + 3 L`. -/
theorem hasDepth_switch :
    HasDepth (2 * F.c + 3 * L) (F.C₂ᴴ * permOp (siteSwap F.f₁ F.f₂ F.places_ne) * F.C₁) := by
  have h1 := (F.depth₂.conjTranspose.mono_region (subset_univ _))
  have h2 := depthOn_univ.mpr (hasDepth_permOp (q := q) (siteSwap F.f₁ F.f₂ F.places_ne))
  have h3 := (F.depth₁.mono_region (subset_univ _))
  exact (((h1.mul h2).mul h3).mono_depth (by omega)).hasDepth

theorem swap_swap_enc (Ψ : Word (Site L ⊕ R) q → ℂ) : F.swap.swap.enc Ψ = F.enc Ψ := rfl

/-- **Mode B.** A free circuit that does not meet the box `B₁` is implemented on vectors of low weight: the
registers are moved to the places `f₁` before and back after. -/
theorem implB {Good : (Word (Site L ⊕ R) q → ℂ) → Prop} {Γ : Finset (Site L ⊕ R)} {d : ℕ}
    {G : Op (Site L ⊕ R) q} (hG : FreeDepthOn Γ d G) (hΓ : Disjoint Γ (F.B₁.map Function.Embedding.inl))
    (hLW : ∀ Ψ, Good Ψ → F.LW Ψ ∧ F.LW (G *ᵥ Ψ)) :
    F.Impl Good (d * (8 * L + 2) + 2 * (2 * F.c + 3 * L)) G := by
  obtain ⟨W, hW, hW'⟩ := F.swap.implA (fun _ => True) hG hΓ
  refine ⟨(F.swap.C₂ᴴ * permOp (siteSwap F.swap.f₁ F.swap.f₂ F.swap.places_ne) * F.swap.C₁) * W *
    (F.C₂ᴴ * permOp (siteSwap F.f₁ F.f₂ F.places_ne) * F.C₁), ?_, fun Ψ hΨ => ?_⟩
  · have h1 := depthOn_univ.mpr (show HasDepth (2 * F.c + 3 * L) _ from F.swap.hasDepth_switch)
    have h2 := depthOn_univ.mpr hW
    have h3 := depthOn_univ.mpr F.hasDepth_switch
    exact (((h1.mul h2).mul h3).mono_depth (by change _ + _ + _ ≤ _; omega)).hasDepth
  · obtain ⟨h1, h2⟩ := hLW Ψ hΨ
    rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, switch h1, hW' Ψ trivial, ← swap_swap_enc]
    exact switch (F := F.swap) ⟨h2.2, h2.1⟩

/-- **The start.** A vector on the torus whose compression is blank at the places `Y₂` is encoded with blank
registers. -/
theorem enc_lift {φ : Word (Site L) q → ℂ} (h : ∀ w, (F.C₂ *ᵥ φ) w ≠ 0 → ∀ y ∈ F.Y₂, w y = 0) :
    F.enc (lift φ) = lift (F.C₂ *ᵥ φ) := by
  rw [enc, extendOp_inl_mulVec_lift]
  refine permOp_mulVec_eq_self (M := univ.map (F.f₂.trans Function.Embedding.inl) ∪ univ.map Function.Embedding.inr)
    (fun y hy => ?_) fun u hu y hy => ?_
  · rcases y with x | r
    · refine regSwap_inl _ fun r hr => hy (mem_union_left _ (mem_map.mpr ⟨r, mem_univ _, ?_⟩))
      rw [← hr]; rfl
    · exact absurd (mem_union_right _ (mem_map_of_mem _ (mem_univ r))) hy
  · rw [lift_apply] at hu
    split_ifs at hu with h0
    · rcases mem_union.mp hy with hy | hy
      · obtain ⟨r, -, rfl⟩ := mem_map.mp hy
        exact h _ hu _ (F.mem₂ r)
      · obtain ⟨r, -, rfl⟩ := mem_map.mp hy
        exact congrFun h0 r
    · exact absurd rfl hu

/-- **The end.** The test of blank letters on `Y₂` is the test of blank registers. -/
theorem letterProj_enc {Φ : Word (Site L ⊕ R) q → ℂ} (hΦ : LowWeight F.B₂ F.θ Φ) :
    extendOp Function.Embedding.inl (letterProj F.Y₂ (0 : Word (Site L) q)) *ᵥ F.enc Φ =
      F.enc (letterProj (univ.map Function.Embedding.inr) 0 *ᵥ Φ) := by
  have hs₂ : SupportedOn (F.B₂.map Function.Embedding.inl)
      (extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.C₂) :=
    supportedOn_extendOp _ F.depth₂.supportedOn
  have hcomm : letterProj (univ.map (Function.Embedding.inr : R ↪ Site L ⊕ R)) 0 *
      extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.C₂ =
      extendOp Function.Embedding.inl F.C₂ * letterProj (univ.map Function.Embedding.inr) 0 := by
    refine (FreeCircuits.supportedOn_letterProj _ _).mul_comm hs₂ (disjoint_left.mpr fun y hy hy' => ?_)
    obtain ⟨r, -, rfl⟩ := mem_map.mp hy
    obtain ⟨x, -, hx⟩ := mem_map.mp hy'
    cases hx
  have hblank := F.clears₂.lift hΦ
  have e1 : extendOp (Function.Embedding.inl : Site L ↪ Site L ⊕ R) (letterProj F.Y₂ (0 : Word (Site L) q)) =
      letterProj (F.Y₂.map Function.Embedding.inl) 0 := by
    have h := Blocks.extendOp_letterProj (q := q) (Function.Embedding.inl : Site L ↪ Site L ⊕ R) F.Y₂ 0
    exact h
  have e2 : F.enc (letterProj (univ.map Function.Embedding.inr) 0 *ᵥ Φ) =
      permOp (regSwap F.f₂) *ᵥ (letterProj (univ.map (Function.Embedding.inr : R ↪ Site L ⊕ R)) 0 *ᵥ
        (extendOp Function.Embedding.inl F.C₂ *ᵥ Φ)) := by
    rw [enc]; simp only [mulVec_mulVec]; rw [hcomm]
  rw [e1, e2, enc]
  funext u
  rw [letterProj, mulVec_diagonal, permOp_mulVec, permOp_mulVec, letterProj, mulVec_diagonal]
  by_cases hv : (extendOp Function.Embedding.inl F.C₂ *ᵥ Φ) (u ∘ regSwap F.f₂) = 0
  · rw [hv, mul_zero, mul_zero]
  · congr 1
    have hb := hblank _ hv
    refine if_congr ⟨fun H y hy => ?_, fun H y hy => ?_⟩ rfl rfl
    · obtain ⟨r, -, rfl⟩ := mem_map.mp hy
      have := H (Sum.inl (F.f₂ r)) (mem_map_of_mem _ (F.mem₂ r))
      change u (regSwap F.f₂ (Sum.inr r)) = 0
      rw [regSwap_inr]
      exact this
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      change u (Sum.inl x) = 0
      by_cases hr : ∃ r, F.f₂ r = x
      · obtain ⟨r, rfl⟩ := hr
        have := H (Sum.inr r) (mem_map_of_mem _ (mem_univ r))
        rw [Function.comp_apply, regSwap_inr] at this
        exact this
      · push Not at hr
        have := hb x hx
        rw [Function.comp_apply, regSwap_inl _ hr] at this
        exact this

end Frame

end Frame

/-! ### Products with reuse of the work -/

section Tree
variable {Y ι : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ} [NeZero q]

/-- **Products with reuse of the work.** The factors `s i` of the list `l` share the same work spins. At the level
`k + 1` the two halves of the list are separated by the test `T k`, which writes into the flag `k` whether the work
and the flags of the lower levels are blank (`HasBlock.mul_reuse`). -/
def reuseTree (T : ℕ → Op Y q) (s : ι → Op Y q) : ℕ → List ι → Op Y q
  | 0, l => (l.map s).prod
  | k + 1, l => reuseTree T s k (l.take (2 ^ k)) * T k * reuseTree T s k (l.drop (2 ^ k))

/-- The work spins and the flags of the levels below `k`. -/
def flagSet (Wo : Finset Y) (fl : ℕ → Y) (k : ℕ) : Finset Y := Wo ∪ (range k).image fl

theorem flagSet_succ (Wo : Finset Y) (fl : ℕ → Y) (k : ℕ) :
    flagSet Wo fl (k + 1) = flagSet Wo fl k ∪ {fl k} := by
  rw [flagSet, flagSet, range_add_one, image_insert, union_assoc, union_comm _ {fl k}, insert_eq]

theorem flagSet_mono (Wo : Finset Y) (fl : ℕ → Y) {j k : ℕ} (h : j ≤ k) : flagSet Wo fl j ⊆ flagSet Wo fl k :=
  union_subset_union subset_rfl (image_subset_image (range_subset_range.mpr h))

/-- Supports of the tree. -/
theorem reuseTree_supportedOn {T : ℕ → Op Y q} {s : ι → Op Y q} {Z : Finset Y} (k : ℕ) {l : List ι}
    (hs : ∀ i ∈ l, SupportedOn Z (s i)) (hT : ∀ j < k, SupportedOn Z (T j)) :
    SupportedOn Z (reuseTree T s k l) := by
  induction k generalizing l with
  | zero =>
    refine SupportedOn.list_prod fun A hA => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact hs i hi
  | succ k ih =>
    have hT' : ∀ j < k, SupportedOn Z (T j) := fun j hj => hT j (by omega)
    exact ((ih (fun i hi => hs i (List.mem_of_mem_take hi)) hT').mul (hT k (by omega))).mul
      (ih (fun i hi => hs i (List.mem_of_mem_drop hi)) hT')

/-- **The matrix element of the tree.** Between blank work and blank flags, the tree is the product of the
matrix elements `C i` of its factors between blank work. -/
theorem reuseTree_element {T : ℕ → Op Y q} {s C : ι → Op Y q} {Wo : Finset Y} {fl : ℕ → Y} (k : ℕ)
    (hfl : ∀ j < k, fl j ∉ flagSet Wo fl j)
    (hT : ∀ j < k, SupportedOn (insert (fl j) (flagSet Wo fl j)) (T j) ∧
      letterProj {fl j} 0 * T j * letterProj {fl j} 0 = letterProj (flagSet Wo fl j) 0 * letterProj {fl j} 0)
    {l : List ι} (hl : l.length ≤ 2 ^ k)
    (hs : ∀ i ∈ l, SupportedOn ((range k).image fl)ᶜ (s i))
    (hC : ∀ i ∈ l, SupportedOn (flagSet Wo fl k)ᶜ (C i))
    (hsC : ∀ i ∈ l, letterProj Wo 0 * s i * letterProj Wo 0 = C i * letterProj Wo 0) :
    letterProj (flagSet Wo fl k) 0 * reuseTree T s k l * letterProj (flagSet Wo fl k) 0 =
      (l.map C).prod * letterProj (flagSet Wo fl k) 0 := by
  induction k generalizing l with
  | zero =>
    have hW : flagSet Wo fl 0 = Wo := by simp [flagSet]
    rw [hW]
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · simp only [reuseTree, List.map_nil, List.prod_nil, Matrix.mul_one, Matrix.one_mul]
      exact (letterProj_isProj _ _).sq
    · simpa [reuseTree] using hsC i (by simp)
    · simp at hl
  | succ k ih =>
    have hsub : (range k).image fl ⊆ (range (k + 1)).image fl :=
      image_subset_image (range_subset_range.mpr (by omega))
    have hFk : flagSet Wo fl k ⊆ flagSet Wo fl (k + 1) := flagSet_mono _ _ (by omega)
    have hfk : fl k ∉ flagSet Wo fl k := hfl k (by omega)
    have hfl' : ∀ j < k, fl j ∉ flagSet Wo fl j := fun j hj => hfl j (by omega)
    have hT' : ∀ j < k, SupportedOn (insert (fl j) (flagSet Wo fl j)) (T j) ∧
        letterProj {fl j} 0 * T j * letterProj {fl j} 0 =
          letterProj (flagSet Wo fl j) 0 * letterProj {fl j} 0 := fun j hj => hT j (by omega)
    have hs' : ∀ i ∈ l, SupportedOn ((range k).image fl)ᶜ (s i) := fun i hi =>
      (hs i hi).mono (compl_subset_compl.mpr hsub)
    have hC' : ∀ i ∈ l, SupportedOn (flagSet Wo fl k)ᶜ (C i) := fun i hi =>
      (hC i hi).mono (compl_subset_compl.mpr hFk)
    have hl1 : (l.take (2 ^ k)).length ≤ 2 ^ k := by simp
    have hl2 : (l.drop (2 ^ k)).length ≤ 2 ^ k := by
      rw [List.length_drop]; rw [pow_succ] at hl; omega
    have ih₁ := ih hfl' hT' hl1 (fun i hi => hs' i (List.mem_of_mem_take hi))
      (fun i hi => hC' i (List.mem_of_mem_take hi)) fun i hi => hsC i (List.mem_of_mem_take hi)
    have ih₂ := ih hfl' hT' hl2 (fun i hi => hs' i (List.mem_of_mem_drop hi))
      (fun i hi => hC' i (List.mem_of_mem_drop hi)) fun i hi => hsC i (List.mem_of_mem_drop hi)
    -- supports off the new flag
    have hoff : ∀ l' : List ι, (∀ i ∈ l', i ∈ l) →
        SupportedOn ({fl k} : Finset Y)ᶜ (reuseTree T s k l') := fun l' hl' =>
      reuseTree_supportedOn k (fun i hi => (hs i (hl' i hi)).mono (compl_subset_compl.mpr (by
        rw [singleton_subset_iff]; exact mem_image_of_mem fl (mem_range.mpr (by omega)))))
        fun j hj => (hT j (by omega)).1.mono (by
          intro y hy
          rw [mem_compl, mem_singleton]
          rintro rfl
          rcases mem_insert.mp hy with h | h
          · exact hfl k (by omega) (by
              rw [flagSet, mem_union, mem_image]
              exact Or.inr ⟨j, mem_range.mpr hj, h.symm⟩)
          · exact hfk (flagSet_mono _ _ hj.le h))
    have hCoff : ∀ l' : List ι, (∀ i ∈ l', i ∈ l) →
        SupportedOn (flagSet Wo fl (k + 1))ᶜ (l'.map C).prod := fun l' hl' =>
      SupportedOn.list_prod fun A hA => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        exact hC i (hl' i hi)
    rw [flagSet_succ, ExecGeometry.letterProj_union]
    have e : (l.map C).prod = ((l.take (2 ^ k)).map C).prod * ((l.drop (2 ^ k)).map C).prod := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    rw [e]
    change letterProj (flagSet Wo fl k) 0 * letterProj {fl k} 0 *
        (reuseTree T s k (l.take (2 ^ k)) * T k * reuseTree T s k (l.drop (2 ^ k))) *
        (letterProj (flagSet Wo fl k) 0 * letterProj {fl k} 0) = _
    have hP := FreeCircuits.supportedOn_letterProj (q := q) (flagSet Wo fl k) 0
    have hQ := FreeCircuits.supportedOn_letterProj (q := q) ({fl k} : Finset Y) 0
    have hPQ : letterProj (flagSet Wo fl k) (0 : Word Y q) * letterProj {fl k} 0 =
        letterProj {fl k} 0 * letterProj (flagSet Wo fl k) 0 := by
      rw [← ExecGeometry.letterProj_union, ← ExecGeometry.letterProj_union, union_comm]
    have hPP := (letterProj_isProj (q := q) (flagSet Wo fl k) 0).sq
    have hQA := hQ.mul_comm (hoff (l.take (2 ^ k)) fun i hi => List.mem_of_mem_take hi) disjoint_compl_right
    have hQB := hQ.mul_comm (hoff (l.drop (2 ^ k)) fun i hi => List.mem_of_mem_drop hi) disjoint_compl_right
    have hdP : Disjoint (flagSet Wo fl k) (flagSet Wo fl (k + 1))ᶜ :=
      disjoint_compl_right_iff.mpr hFk
    have hdQ : Disjoint ({fl k} : Finset Y) (flagSet Wo fl (k + 1))ᶜ :=
      disjoint_compl_right_iff.mpr (by rw [flagSet_succ]; exact subset_union_right)
    have hPA := hP.mul_comm (hCoff (l.take (2 ^ k)) fun i hi => List.mem_of_mem_take hi) hdP
    have hPB := hP.mul_comm (hCoff (l.drop (2 ^ k)) fun i hi => List.mem_of_mem_drop hi) hdP
    have hQCB := hQ.mul_comm (hCoff (l.drop (2 ^ k)) fun i hi => List.mem_of_mem_drop hi) hdQ
    have hTk := (hT k (by omega)).2
    generalize letterProj (flagSet Wo fl k) (0 : Word Y q) = P at *
    generalize letterProj ({fl k} : Finset Y) (0 : Word Y q) = Q at *
    generalize reuseTree T s k (l.take (2 ^ k)) = A at *
    generalize reuseTree T s k (l.drop (2 ^ k)) = B at *
    generalize ((l.take (2 ^ k)).map C).prod = CA at *
    generalize ((l.drop (2 ^ k)).map C).prod = CB at *
    have hQA' : ∀ X, Q * (A * X) = A * (Q * X) := fun X => by rw [← Matrix.mul_assoc, hQA, Matrix.mul_assoc]
    have hQB' : ∀ X, Q * (B * X) = B * (Q * X) := fun X => by rw [← Matrix.mul_assoc, hQB, Matrix.mul_assoc]
    have hQTQ' : ∀ X, Q * (T k * (Q * X)) = P * (Q * X) := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hTk, Matrix.mul_assoc]
    have hPP' : ∀ X, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hPP]
    have hPQP' : ∀ X, P * (Q * (P * X)) = P * (Q * X) := fun X => by
      rw [← Matrix.mul_assoc Q P X, ← hPQ, Matrix.mul_assoc, hPP']
    have hih1' : ∀ X, P * (A * (P * X)) = CA * (P * X) := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ih₁, Matrix.mul_assoc]
    have hih2' : P * (B * P) = CB * P := by rw [← Matrix.mul_assoc, ih₂]
    have hPCB' : ∀ X, P * (CB * X) = CB * (P * X) := fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.mul_assoc]
    have hQCB' : ∀ X, Q * (CB * X) = CB * (Q * X) := fun X => by rw [← Matrix.mul_assoc, hQCB, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [hQA', hPQ, ← hQB' P, hQTQ' (B * P), ← hPQP' (B * P), hih1', hih2', hQCB', hPCB', ← hPQ, hPP']

end Tree

/-! ### Tests of the work, and controlled blocks -/

section Steps
variable {Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ} [NeZero q]

/-- A test of blank letters on `S`, written into one blank spin `h`. -/
theorem exists_test (hq : 2 ≤ q) {S : Finset Y} {h : Y} (hS : h ∉ S) :
    ∃ T : Op Y q, FreeDepthOn (insert h S) (2 * #S ^ 2 + 2) T ∧
      letterProj {h} 0 * T * letterProj {h} 0 = letterProj S 0 * letterProj {h} 0 := by
  classical
  let e : {y : Y // y ≠ h} ↪ Y := Function.Embedding.subtype _
  have hh : ∀ v, e v ≠ h := fun v => v.2
  let S' : Finset {y : Y // y ≠ h} := S.subtype (· ≠ h)
  have hS' : S'.map e = S := by
    ext y
    simp only [S', e, mem_map, mem_subtype, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨z, hz⟩, hzS, rfl⟩
      exact hzS
    · intro hy
      exact ⟨⟨y, fun h' => hS (h' ▸ hy)⟩, hy, rfl⟩
  obtain ⟨G, hG, hGe⟩ := exists_proj_circuit e S' (0 : Word {y : Y // y ≠ h} q) hq hh
  have hcard : #S' = #S := by rw [← hS', card_map]
  rw [hS', hcard] at hG
  refine ⟨G, hG, ?_⟩
  have hfill : ∀ i : Word Y q, i h = 0 → fillWord e 0 (fun v => i (e v)) = i := by
    intro i hi
    funext y
    by_cases hy : y = h
    · subst hy
      rw [fillWord_off e 0 _ hh, hi]
      rfl
    · exact fillWord_apply e 0 (fun v => i (e v)) ⟨y, hy⟩
  ext i j
  simp only [letterProj, diagonal_mul, mul_diagonal, diagonal_apply]
  by_cases hi : AgreeOn {h} i 0
  · by_cases hj : AgreeOn {h} j 0
    · have hi' : i h = 0 := hi h (mem_singleton_self h)
      have hj' : j h = 0 := hj h (mem_singleton_self h)
      have := congrFun (congrFun hGe (fun v => i (e v))) (fun v => j (e v))
      rw [addWord_star_mul_mul, submatrix_apply, hfill i hi', hfill j hj', letterProj, diagonal_apply] at this
      rw [if_pos hi, if_pos hj, this, one_mul, mul_one]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, mul_one]
        refine if_congr ⟨fun H y hy => ?_, fun H v hv => ?_⟩ rfl rfl
        · by_cases hyh : y = h
          · subst hyh; exact hi'
          · exact H ⟨y, hyh⟩ (by simp [S', hy])
        · exact H _ (by simpa [S'] using hv)
      · have hne : ¬ ((fun v => i (e v)) = fun v => j (e v)) := by
          intro H
          apply hij
          funext y
          by_cases hyh : y = h
          · subst hyh; rw [hi', hj']
          · exact congrFun H ⟨y, hyh⟩
        rw [if_neg hne, if_neg hij, zero_mul]
    · rw [if_neg hj, mul_zero]
      by_cases hij : i = j
      · subst hij; exact absurd hi hj
      · rw [if_neg hij, zero_mul]
  · rw [if_neg hi, zero_mul, zero_mul]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_neg hi, mul_zero]
    · rw [if_neg hij, zero_mul]

/-- Controls commute with tests of blank letters. -/
theorem letterProj_controlled {W : Finset Y} {P : Word Y q → Prop} {M M' : Op Y q}
    (h : letterProj W 0 * M * letterProj W 0 = M' * letterProj W 0) :
    letterProj W 0 * controlled P M * letterProj W 0 = controlled P M' * letterProj W 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  simp only [letterProj, diagonal_mul, mul_diagonal] at h1 ⊢
  by_cases hP : P i
  · rw [controlled_of_pos hP, controlled_of_pos hP]
    exact h1
  · rw [controlled_of_neg hP, controlled_of_neg hP]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq]
      split_ifs <;> simp
    · rw [one_apply_ne hij]
      simp

/-- **A block under the control of the key.** A block of the operator `A` on the spins `ε x`, with the work spins
`ω j`, is applied if the word has the property `P`, which reads the letters on `S`. The resulting circuit changes
only the spins `ε x` and the work, and only if `P` holds. -/
theorem exists_step {X : Type*} [Fintype X] [DecidableEq X] {d w : ℕ} {A : Op X q}
    (hA : HasBlock d w 1 A) (ε : X ↪ Y) (ω : Fin w ↪ Y) (hεω : ∀ x j, ε x ≠ ω j)
    {S : Finset Y} {P : Word Y q → Prop} (hP : ReadsOn S P) (hS : Disjoint S (univ.map ε ∪ univ.map ω)) :
    ∃ G : Op Y q, FreeDepthOn (S ∪ (univ.map ε ∪ univ.map ω))
        (d * ((Fintype.card X + w + 1) * synthDepth q (#S + 2))) G ∧
      letterProj (univ.map ω) 0 * G * letterProj (univ.map ω) 0 =
        controlled P (extendOp ε A) * letterProj (univ.map ω) 0 ∧
      ∀ u u', G u' u ≠ 0 → (P u ∧ AgreeOff (univ.map ε ∪ univ.map ω) u' u) ∨ u' = u := by
  obtain ⟨-, U, hU, hUA⟩ := hA
  have hinj : Function.Injective (Sum.elim ε ω) := by
    intro a b hab
    rcases a with x | j <;> rcases b with x' | j'
    · exact congrArg Sum.inl (ε.injective hab)
    · exact absurd hab (hεω x j')
    · exact absurd hab.symm (hεω x' j)
    · exact congrArg Sum.inr (ω.injective hab)
  let E : X ⊕ Fin w ↪ Y := ⟨Sum.elim ε ω, hinj⟩
  have hEr : univ.map E = univ.map ε ∪ univ.map ω := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨a | j, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  have hcard : #(univ.map E) = Fintype.card X + w := by
    rw [card_map, card_univ, Fintype.card_sum, Fintype.card_fin]
  have hUE := hU.extend E
  refine ⟨controlled P (extendOp E U), ?_, ?_, ?_⟩
  · have := hUE.controlled hP (by rwa [hEr])
    rwa [hcard, hEr] at this
  · apply letterProj_controlled
    have h1 := ExecGeometry.blank_element E U
    have e1 : (Function.Embedding.inr.trans E : Fin w ↪ Y) = ω := by ext j; rfl
    have e2 : (Function.Embedding.inl.trans E : X ↪ Y) = ε := by ext x; rfl
    have e3 : (addWord Function.Embedding.inl 0)ᴴ * U * addWord Function.Embedding.inl 0 = A := by
      change (blankIn w)ᴴ * U * blankIn w = A
      rw [hUA, Complex.ofReal_one, inv_one, one_smul]
    rw [e1, e2, e3] at h1
    exact h1
  · intro u u' h
    by_cases hP' : P u'
    · rw [controlled_of_pos hP', extendOp_apply] at h
      split_ifs at h with hag
      · rw [hEr] at hag
        exact Or.inl ⟨(hP.iff_of_agreeOff hS hag).mp hP', hag⟩
      · exact absurd rfl h
    · rw [controlled_of_neg hP'] at h
      right
      by_contra hne
      exact h (one_apply_ne hne)

end Steps

/-! ### The tree on the torus -/

section TreeImpl
variable {L q : ℕ} [NeZero L] [NeZero q] {R ι : Type*} [Fintype R] [DecidableEq R]

/-- **The tree on the torus.** If every factor and every test is implemented and keeps the property `Good`, so
is the tree. -/
theorem Frame.Impl.reuseTree {F : Frame L q R} {Good : (Word (Site L ⊕ R) q → ℂ) → Prop}
    {T : ℕ → Op (Site L ⊕ R) q} {s : ι → Op (Site L ⊕ R) q} {Ds DT : ℕ} (k : ℕ) {l : List ι}
    (hl : l.length ≤ 2 ^ k) (hs : ∀ i ∈ l, F.Impl Good Ds (s i) ∧ ∀ Ψ, Good Ψ → Good (s i *ᵥ Ψ))
    (hT : ∀ j < k, F.Impl Good DT (T j) ∧ ∀ Ψ, Good Ψ → Good (T j *ᵥ Ψ)) :
    F.Impl Good (2 ^ k * Ds + (2 ^ k - 1) * DT) (SerialUpdate.reuseTree T s k l) ∧
      ∀ Ψ, Good Ψ → Good (SerialUpdate.reuseTree T s k l *ᵥ Ψ) := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · refine ⟨(Frame.impl_one Good).mono (Nat.zero_le _) fun _ h => h, fun Ψ hΨ => ?_⟩
      simpa [SerialUpdate.reuseTree] using hΨ
    · obtain ⟨h1, h2⟩ := hs i (by simp)
      refine ⟨?_, fun Ψ hΨ => ?_⟩
      · simpa [SerialUpdate.reuseTree] using h1.mono (by omega) fun _ h => h
      · simpa [SerialUpdate.reuseTree] using h2 Ψ hΨ
    · simp at hl
  | succ k ih =>
    have hT' : ∀ j < k, F.Impl Good DT (T j) ∧ ∀ Ψ, Good Ψ → Good (T j *ᵥ Ψ) := fun j hj => hT j (by omega)
    obtain ⟨hA, hA'⟩ := ih (l := l.take (2 ^ k)) (by simp) (fun i hi => hs i (List.mem_of_mem_take hi)) hT'
    obtain ⟨hB, hB'⟩ := ih (l := l.drop (2 ^ k)) (by rw [List.length_drop]; rw [pow_succ] at hl; omega)
      (fun i hi => hs i (List.mem_of_mem_drop hi)) hT'
    obtain ⟨hK, hK'⟩ := hT k (by omega)
    refine ⟨((hA.mul hK hK').mul hB hB').mono ?_ fun _ h => h, fun Ψ hΨ => ?_⟩
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := k))
      have e : 2 ^ (k + 1) - 1 = 2 * a + 1 := by rw [pow_succ, ha]; omega
      rw [e, pow_succ, ha, Nat.add_sub_cancel_left]
      nlinarith
    change (_ * _ * _) *ᵥ Ψ |> Good
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hA' _ (hK' _ (hB' _ hΨ))

end TreeImpl

end SerialUpdate

end GibbsDepth
