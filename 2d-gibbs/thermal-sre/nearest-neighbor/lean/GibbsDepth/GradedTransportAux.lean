import GibbsDepth.GradedTransport
import GibbsDepth.Transport
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Graded transport: the substitution (431) on power series of operators

All objects of the graded transport (Section 17.5 with the formal parameter `t` of Section 18.7) are
formal power series `(Op V q)⟦X⟧`. The identities hold exactly, coefficient by coefficient.

* `pt Z`: the partial trace over `Z`, coefficientwise. `SSupp Z φ`: all coefficients of `φ` are
  supported on `Z`.
* `avg x ξ A = Tr_x(A ξ_x)` and `step`: `A ↦ avg A + K (A - avg A)` with `K = 1 - F⁻¹ F_x̄`, the
  substitution (431) in the left version (the new factor acts after `A`).
* `psi_step`: the step keeps `Ψ(A) = Tr_I(F A Ξ)` exactly, for an input `Ξ = ξ_x Ξ'` with `Ξ'`
  trivial at `x` and `Tr_x ξ_x = 1` identically in `t`.
* `step_trivAt`, `step_trivOther`: a step at `x` raises the order of triviality at `x` by one and
  keeps the order at the other sites; `sweep_trivBelow`: one sweep over `Q` raises the order of
  triviality on `Q` by one, so `n` sweeps clear `Q` modulo `tⁿ` (`sweeps_trivBelow`).
-/

noncomputable section
open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace GradedTransport
open Transport

section Series
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Coefficientwise maps and supports -/

/-- A linear map applied to every coefficient of a power series of operators. -/
def cmap (L : Op V q →ₗ[ℂ] Op V q) (φ : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => L (coeff n φ)

@[simp] theorem coeff_cmap (L : Op V q →ₗ[ℂ] Op V q) (φ : (Op V q)⟦X⟧) (n : ℕ) :
    coeff n (cmap L φ) = L (coeff n φ) := coeff_mk _ _

theorem cmap_add (L : Op V q →ₗ[ℂ] Op V q) (φ ψ : (Op V q)⟦X⟧) :
    cmap L (φ + ψ) = cmap L φ + cmap L ψ :=
  PowerSeries.ext fun n => by simp only [coeff_cmap, map_add]

theorem cmap_sub (L : Op V q →ₗ[ℂ] Op V q) (φ ψ : (Op V q)⟦X⟧) :
    cmap L (φ - ψ) = cmap L φ - cmap L ψ :=
  PowerSeries.ext fun n => by simp only [coeff_cmap, map_sub]

theorem cmap_zero (L : Op V q →ₗ[ℂ] Op V q) : cmap L (0 : (Op V q)⟦X⟧) = 0 :=
  PowerSeries.ext fun n => by simp only [coeff_cmap, map_zero]

/-- The partial trace over `Z`, coefficientwise. -/
def pt (Z : Finset V) (φ : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := cmap (ptrace Z) φ

@[simp] theorem coeff_pt (Z : Finset V) (φ : (Op V q)⟦X⟧) (n : ℕ) :
    coeff n (pt Z φ) = ptrace Z (coeff n φ) := coeff_cmap _ _ _

theorem pt_add (Z : Finset V) (φ ψ : (Op V q)⟦X⟧) : pt Z (φ + ψ) = pt Z φ + pt Z ψ := cmap_add _ _ _

theorem pt_sub (Z : Finset V) (φ ψ : (Op V q)⟦X⟧) : pt Z (φ - ψ) = pt Z φ - pt Z ψ := cmap_sub _ _ _

theorem pt_zero (Z : Finset V) : pt Z (0 : (Op V q)⟦X⟧) = 0 := cmap_zero _

/-- All coefficients are supported on `Z`. -/
def SSupp (Z : Finset V) (φ : (Op V q)⟦X⟧) : Prop := ∀ n, SupportedOn Z (coeff n φ)

namespace SSupp
variable {Z Z' : Finset V} {φ ψ : (Op V q)⟦X⟧}

theorem mono (h : SSupp Z φ) (hZ : Z ⊆ Z') : SSupp Z' φ := fun n => (h n).mono hZ

theorem add (h : SSupp Z φ) (h' : SSupp Z ψ) : SSupp Z (φ + ψ) := fun n => by
  rw [map_add]
  exact (h n).add (h' n)

theorem sub (h : SSupp Z φ) (h' : SSupp Z ψ) : SSupp Z (φ - ψ) := fun n => by
  rw [map_sub]
  exact (h n).sub (h' n)

theorem mul (h : SSupp Z φ) (h' : SSupp Z ψ) : SSupp Z (φ * ψ) := fun n => by
  rw [coeff_mul]
  exact SupportedOn.sum fun p _ => (h p.1).mul (h' p.2)

theorem one : SSupp Z (1 : (Op V q)⟦X⟧) := fun n => by
  rw [coeff_one]
  split_ifs
  · exact SupportedOn.one _
  · exact supportedOn_zero _

theorem zero : SSupp Z (0 : (Op V q)⟦X⟧) := fun n => by
  rw [map_zero]
  exact supportedOn_zero _

theorem C {a : Op V q} (h : SupportedOn Z a) : SSupp Z (PowerSeries.C a) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact h
  · exact supportedOn_zero _

theorem inter (h : SSupp Z φ) (h' : SSupp Z' φ) : SSupp (Z ∩ Z') φ := fun n => (h n).inter (h' n)

theorem pt (h : SSupp Z' φ) (Z : Finset V) : SSupp (Z' \ Z) (GradedTransport.pt Z φ) := fun n => by
  rw [coeff_pt, ptrace_apply]
  exact ((h n).expect Z).smul _

/-- Power series supported on disjoint regions commute. -/
theorem comm (h : SSupp Z φ) (h' : SSupp Z' ψ) (hd : Disjoint Z Z') : φ * ψ = ψ * φ :=
  PowerSeries.ext fun n => by
    rw [coeff_mul, coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => coeff p.1 ψ * coeff p.2 φ)]
    exact sum_congr rfl fun p _ => (h p.1).mul_comm (h' p.2) hd

end SSupp

theorem sSupp_pt (Z : Finset V) (φ : (Op V q)⟦X⟧) : SSupp Zᶜ (pt Z φ) := fun n => by
  rw [coeff_pt, ptrace_apply]
  exact (supportedOn_expect Z _).smul _

/-- The partial trace over `Z` is a bimodule map over the series that act trivially on `Z`. -/
theorem pt_mul_left {Z : Finset V} {B : (Op V q)⟦X⟧} (hB : SSupp Zᶜ B) (A : (Op V q)⟦X⟧) :
    pt Z (B * A) = B * pt Z A := PowerSeries.ext fun n => by
  rw [coeff_pt, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_pt, ptrace_apply, ptrace_apply, expect_mul_left (hB p.1), Matrix.mul_smul]

theorem pt_mul_right {Z : Finset V} {B : (Op V q)⟦X⟧} (hB : SSupp Zᶜ B) (A : (Op V q)⟦X⟧) :
    pt Z (A * B) = pt Z A * B := PowerSeries.ext fun n => by
  rw [coeff_pt, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_pt, ptrace_apply, ptrace_apply, expect_mul_right _ (hB p.2), Matrix.smul_mul]

theorem ptrace_erase_ptrace {I : Finset V} {x : V} (hx : x ∈ I) (A : Op V q) :
    ptrace (I.erase x) (ptrace {x} A) = ptrace I A := by
  have e : I.erase x ∪ {x} = I := by rw [union_comm, ← insert_eq, insert_erase hx]
  rw [ptrace_apply, ptrace_apply, ptrace_apply, map_smul, expect_expect, smul_smul, ← pow_add,
    card_erase_of_mem hx, card_singleton, Nat.sub_add_cancel (card_pos.mpr ⟨x, hx⟩), e]

theorem pt_erase_pt {I : Finset V} {x : V} (hx : x ∈ I) (A : (Op V q)⟦X⟧) :
    pt (I.erase x) (pt {x} A) = pt I A := PowerSeries.ext fun n => by
  simp only [coeff_pt]
  exact ptrace_erase_ptrace hx _

/-! ### The substitution (431) -/

/-- The one-site average `Tr_x(A ξ_x)` (left version of Eq. (430)). -/
def avg (x : V) (ξx A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := pt {x} (A * ξx)

/-- The substitution (431), left version: `A ↦ E A + K (A - E A)` with `K = 1 - Fi Fx`. -/
def step (Fi Fx : (Op V q)⟦X⟧) (x : V) (ξx A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ :=
  avg x ξx A + (1 - Fi * Fx) * (A - avg x ξx A)

/-- `Ψ(A) = Tr_I(F A Ξ)`. -/
def psi (I : Finset V) (F Ξ A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := pt I (F * A * Ξ)

theorem psi_add (I : Finset V) (F Ξ A B : (Op V q)⟦X⟧) :
    psi I F Ξ (A + B) = psi I F Ξ A + psi I F Ξ B := by
  rw [psi, psi, psi, mul_add, add_mul, pt_add]

theorem psi_sub (I : Finset V) (F Ξ A B : (Op V q)⟦X⟧) :
    psi I F Ξ (A - B) = psi I F Ξ A - psi I F Ξ B := by
  rw [psi, psi, psi, mul_sub, sub_mul, pt_sub]

theorem sSupp_avg (x : V) (ξx A : (Op V q)⟦X⟧) : SSupp {x}ᶜ (avg x ξx A) := sSupp_pt _ _

/-- The average is unital: `Tr_x((A - E A) ξ_x) = 0` when `Tr_x ξ_x = 1`. -/
theorem pt_sub_avg {x : V} {ξx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1) (A : (Op V q)⟦X⟧) :
    pt {x} ((A - avg x ξx A) * ξx) = 0 := by
  rw [sub_mul, pt_sub, pt_mul_left (sSupp_avg x ξx A), hξ, mul_one, avg, sub_self]

/-- **The substitution keeps `Ψ`** (Eq. (431), exactly in `t`). -/
theorem psi_step {I : Finset V} {x : V} (hx : x ∈ I) {F Fi Fx Ξ Ξ' ξx : (Op V q)⟦X⟧}
    (hFi : F * Fi = 1) (hFx : SSupp {x}ᶜ Fx) (hξ : pt {x} ξx = 1) (hΞ : Ξ = ξx * Ξ')
    (hΞ' : SSupp {x}ᶜ Ξ') (A : (Op V q)⟦X⟧) :
    psi I F Ξ (step Fi Fx x ξx A) = psi I F Ξ A := by
  have h0 : pt I (Fx * (A - avg x ξx A) * Ξ) = 0 := by
    rw [← pt_erase_pt hx, hΞ, show Fx * (A - avg x ξx A) * (ξx * Ξ') =
      Fx * ((A - avg x ξx A) * ξx) * Ξ' by noncomm_ring, pt_mul_right hΞ', pt_mul_left hFx,
      pt_sub_avg hξ, mul_zero, zero_mul, pt_zero]
  have e : F * step Fi Fx x ξx A * Ξ =
      F * A * Ξ - (F * Fi) * Fx * (A - avg x ξx A) * Ξ := by
    rw [step]
    noncomm_ring
  rw [psi, e, hFi, one_mul, pt_sub, h0, sub_zero, psi]

/-! ### Orders of triviality -/

/-- The coefficients below `k` act trivially at every site of `Q`. -/
def TrivBelow (Q : Finset V) (k : ℕ) (A : (Op V q)⟦X⟧) : Prop :=
  ∀ x ∈ Q, ∀ n < k, SupportedOn {x}ᶜ (coeff n A)

/-- Below the order of triviality at `x`, the average at `x` changes nothing. -/
theorem coeff_avg_of_triv {x : V} {ξx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1) {k : ℕ}
    {A : (Op V q)⟦X⟧} (hA : ∀ n < k, SupportedOn {x}ᶜ (coeff n A)) {n : ℕ} (hn : n < k) :
    coeff n (avg x ξx A) = coeff n A := by
  rw [avg, coeff_pt, coeff_mul, map_sum]
  have e : ∀ p ∈ antidiagonal n, ptrace {x} (coeff p.1 A * coeff p.2 ξx) =
      coeff p.1 A * coeff p.2 (pt {x} ξx) := fun p hp => by
    have := antidiagonal.fst_le hp
    rw [coeff_pt, ptrace_apply, ptrace_apply, expect_mul_left (hA p.1 (by omega)), Matrix.mul_smul]
  rw [sum_congr rfl e, ← coeff_mul, hξ, mul_one]

/-- The average at `x` keeps the triviality at the other sites. -/
theorem avg_triv_other {x y : V} (hy : y ≠ x) {ξx : (Op V q)⟦X⟧} (hξs : SSupp {x} ξx) {m : ℕ}
    {A : (Op V q)⟦X⟧} (hA : ∀ n < m, SupportedOn {y}ᶜ (coeff n A)) :
    ∀ n < m, SupportedOn {y}ᶜ (coeff n (avg x ξx A)) := fun n hn => by
  rw [avg, coeff_pt, coeff_mul, ptrace_apply]
  refine ((SupportedOn.expect ?_ {x}).smul _).mono sdiff_subset
  refine SupportedOn.sum fun p hp => ?_
  have := antidiagonal.fst_le hp
  refine (hA p.1 (by omega)).mul ((hξs p.2).mono ?_)
  intro z hz
  rw [mem_singleton.mp hz, mem_compl, mem_singleton]
  exact fun h => hy h.symm

/-- A product with a series without constant term raises the order of vanishing. -/
theorem coeff_mul_eq_zero_of {K D : (Op V q)⟦X⟧} (hK : coeff 0 K = 0) {k : ℕ}
    (hD : ∀ n < k, coeff n D = 0) : ∀ n < k + 1, coeff n (K * D) = 0 := fun n hn => by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [h, hK, Matrix.zero_mul]
  · rw [hD p.2 (by omega), Matrix.mul_zero]

theorem coeff_step_K {x : V} {ξx Fi Fx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1)
    (hK : coeff 0 (1 - Fi * Fx) = 0) {k : ℕ} {A : (Op V q)⟦X⟧}
    (hA : ∀ n < k, SupportedOn {x}ᶜ (coeff n A)) :
    ∀ n < k + 1, coeff n ((1 - Fi * Fx) * (A - avg x ξx A)) = 0 :=
  coeff_mul_eq_zero_of hK fun n hn => by rw [map_sub, coeff_avg_of_triv hξ hA hn, sub_self]

/-- **A step at `x` raises the order of triviality at `x` by one.** -/
theorem step_trivAt {x : V} {ξx Fi Fx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1)
    (hK : coeff 0 (1 - Fi * Fx) = 0) {k : ℕ} {A : (Op V q)⟦X⟧}
    (hA : ∀ n < k, SupportedOn {x}ᶜ (coeff n A)) :
    ∀ n < k + 1, SupportedOn {x}ᶜ (coeff n (step Fi Fx x ξx A)) := fun n hn => by
  rw [step, map_add, coeff_step_K hξ hK hA n hn, add_zero]
  exact sSupp_avg x ξx A n

/-- **A step at `x` keeps the order of triviality at the other sites** (up to `k + 1`). -/
theorem step_trivOther {x y : V} (hy : y ≠ x) {ξx Fi Fx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1)
    (hξs : SSupp {x} ξx) (hK : coeff 0 (1 - Fi * Fx) = 0) {k m : ℕ} (hm : m ≤ k + 1)
    {A : (Op V q)⟦X⟧} (hA : ∀ n < k, SupportedOn {x}ᶜ (coeff n A))
    (hAy : ∀ n < m, SupportedOn {y}ᶜ (coeff n A)) :
    ∀ n < m, SupportedOn {y}ᶜ (coeff n (step Fi Fx x ξx A)) := fun n hn => by
  rw [step, map_add, coeff_step_K hξ hK hA n (by omega), add_zero]
  exact avg_triv_other hy hξs hAy n hn

/-! ### Sweeps -/

/-- One sweep: the steps at the sites of the list `L`, in this order. -/
def sweep (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (L : List V) (A : (Op V q)⟦X⟧) :
    (Op V q)⟦X⟧ :=
  L.foldl (fun A x => step Fi (Fx x) x (ξ x) A) A

theorem sweep_nil (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (A : (Op V q)⟦X⟧) :
    sweep Fi Fx ξ [] A = A := rfl

theorem sweep_cons (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (x : V) (L : List V)
    (A : (Op V q)⟦X⟧) : sweep Fi Fx ξ (x :: L) A = sweep Fi Fx ξ L (step Fi (Fx x) x (ξ x) A) := rfl

/-- The data of the transport at the sites of `I`: `F Fi = 1`, `F_x̄` trivial at `x`, `K_x` without
constant term, `Tr_x ξ_x = 1`, `ξ_x` on `x`, and the input `Ξ = ξ_x Ξ'_x` with `Ξ'_x` trivial at `x`. -/
structure SiteData (I : Finset V) (F Fi Ξ : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) : Prop where
  inv : F * Fi = 1
  miss : ∀ x ∈ I, SSupp {x}ᶜ (Fx x)
  const : ∀ x ∈ I, coeff 0 (1 - Fi * Fx x) = 0
  tr : ∀ x ∈ I, pt {x} (ξ x) = 1
  supp : ∀ x ∈ I, SSupp {x} (ξ x)
  split : ∀ x ∈ I, ∃ Ξ', Ξ = ξ x * Ξ' ∧ SSupp {x}ᶜ Ξ'

variable {I : Finset V} {F Fi Ξ : (Op V q)⟦X⟧} {Fx ξ : V → (Op V q)⟦X⟧}

/-- **A sweep keeps `Ψ`.** -/
theorem psi_sweep (H : SiteData I F Fi Ξ Fx ξ) {L : List V} (hL : ∀ x ∈ L, x ∈ I)
    (A : (Op V q)⟦X⟧) : psi I F Ξ (sweep Fi Fx ξ L A) = psi I F Ξ A := by
  induction L generalizing A with
  | nil => rfl
  | cons x L ih =>
    rw [sweep_cons, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]
    have hx := hL x List.mem_cons_self
    obtain ⟨Ξ', h1, h2⟩ := H.split x hx
    exact psi_step hx H.inv (H.miss x hx) (H.tr x hx) h1 h2 A

/-- The invariant of a sweep: the order `k` on `Q`, and the order `k + 1` on the sites done. -/
theorem sweep_triv_aux (H : SiteData I F Fi Ξ Fx ξ) {Q P : Finset V} (hQ : Q ⊆ I) {k : ℕ}
    {L : List V} (hL : ∀ x ∈ L, x ∈ Q) {A : (Op V q)⟦X⟧} (hA : TrivBelow Q k A)
    (hP : TrivBelow P (k + 1) A) :
    TrivBelow Q k (sweep Fi Fx ξ L A) ∧ TrivBelow (P ∪ L.toFinset) (k + 1) (sweep Fi Fx ξ L A) := by
  induction L generalizing A P with
  | nil => exact ⟨hA, by simpa using hP⟩
  | cons x L ih =>
    have hx : x ∈ Q := hL x List.mem_cons_self
    have hxI := hQ hx
    have hAx := hA x hx
    rw [sweep_cons]
    have h1 : TrivBelow Q k (step Fi (Fx x) x (ξ x) A) := fun y hy => by
      by_cases hyx : y = x
      · subst hyx
        exact fun n hn => step_trivAt (H.tr y hxI) (H.const y hxI) hAx n (by omega)
      · exact step_trivOther hyx (H.tr x hxI) (H.supp x hxI) (H.const x hxI) (Nat.le_succ k) hAx
          (hA y hy)
    have h2 : TrivBelow (insert x P) (k + 1) (step Fi (Fx x) x (ξ x) A) := fun y hy => by
      by_cases hyx : y = x
      · subst hyx
        exact step_trivAt (H.tr y hxI) (H.const y hxI) hAx
      · exact step_trivOther hyx (H.tr x hxI) (H.supp x hxI) (H.const x hxI) le_rfl hAx
          (hP y ((mem_insert.mp hy).resolve_left hyx))
    obtain ⟨h3, h4⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) h1 h2
    refine ⟨h3, fun y hy => h4 y ?_⟩
    rw [List.toFinset_cons, mem_union, mem_insert] at hy
    rw [mem_union, mem_insert]
    tauto

/-- **One sweep over all sites of `Q` raises the order of triviality on `Q` by one.** -/
theorem sweep_trivBelow (H : SiteData I F Fi Ξ Fx ξ) {Q : Finset V} (hQ : Q ⊆ I) {k : ℕ}
    {L : List V} (hL : ∀ x ∈ L, x ∈ Q) (hLQ : ∀ x ∈ Q, x ∈ L) {A : (Op V q)⟦X⟧}
    (hA : TrivBelow Q k A) : TrivBelow Q (k + 1) (sweep Fi Fx ξ L A) := by
  have h := (sweep_triv_aux H hQ hL hA (P := ∅) fun y hy => absurd hy (notMem_empty y)).2
  exact fun y hy => h y (by simpa using hLQ y hy)

/-- `n` sweeps. -/
def sweeps (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (L : List V) (n : ℕ) (A : (Op V q)⟦X⟧) :
    (Op V q)⟦X⟧ :=
  (sweep Fi Fx ξ L)^[n] A

theorem psi_sweeps (H : SiteData I F Fi Ξ Fx ξ) {L : List V} (hL : ∀ x ∈ L, x ∈ I) (n : ℕ)
    (A : (Op V q)⟦X⟧) : psi I F Ξ (sweeps Fi Fx ξ L n A) = psi I F Ξ A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [sweeps, Function.iterate_succ_apply, ← sweeps, ih, psi_sweep H hL]

/-- **`n` sweeps clear `Q` modulo `tⁿ`.** -/
theorem sweeps_trivBelow (H : SiteData I F Fi Ξ Fx ξ) {Q : Finset V} (hQ : Q ⊆ I) {L : List V}
    (hL : ∀ x ∈ L, x ∈ Q) (hLQ : ∀ x ∈ Q, x ∈ L) (n : ℕ) (A : (Op V q)⟦X⟧) :
    TrivBelow Q n (sweeps Fi Fx ξ L n A) := by
  induction n generalizing A with
  | zero => exact fun x _ n hn => absurd hn (Nat.not_lt_zero n)
  | succ n ih =>
    rw [sweeps, Function.iterate_succ_apply']
    exact sweep_trivBelow H hQ hL hLQ (ih A)

/-! ### Degrees -/

/-- The coefficients below `m` vanish. -/
def ZeroBelow (m : ℕ) (A : (Op V q)⟦X⟧) : Prop := ∀ n < m, coeff n A = 0

/-- Two series agree below the degree `m`. -/
def EqBelow (m : ℕ) (A B : (Op V q)⟦X⟧) : Prop := ∀ n < m, coeff n A = coeff n B

theorem EqBelow.refl (m : ℕ) (A : (Op V q)⟦X⟧) : EqBelow m A A := fun _ _ => rfl

theorem EqBelow.symm {m : ℕ} {A B : (Op V q)⟦X⟧} (h : EqBelow m A B) : EqBelow m B A :=
  fun n hn => (h n hn).symm

theorem EqBelow.trans {m : ℕ} {A B C : (Op V q)⟦X⟧} (h : EqBelow m A B) (h' : EqBelow m B C) :
    EqBelow m A C := fun n hn => (h n hn).trans (h' n hn)

theorem EqBelow.add {m : ℕ} {A B A' B' : (Op V q)⟦X⟧} (h : EqBelow m A B) (h' : EqBelow m A' B') :
    EqBelow m (A + A') (B + B') := fun n hn => by rw [map_add, map_add, h n hn, h' n hn]

theorem eqBelow_iff_zeroBelow {m : ℕ} {A B : (Op V q)⟦X⟧} : EqBelow m A B ↔ ZeroBelow m (A - B) :=
  ⟨fun h n hn => by rw [map_sub, h n hn, sub_self],
    fun h n hn => sub_eq_zero.mp (by rw [← map_sub]; exact h n hn)⟩

theorem ZeroBelow.mul_left {m : ℕ} {D : (Op V q)⟦X⟧} (h : ZeroBelow m D) (K : (Op V q)⟦X⟧) :
    ZeroBelow m (K * D) := fun n hn => by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have := antidiagonal.snd_le hp
  rw [h p.2 (by omega), Matrix.mul_zero]

theorem ZeroBelow.mul_right {m : ℕ} {D : (Op V q)⟦X⟧} (h : ZeroBelow m D) (K : (Op V q)⟦X⟧) :
    ZeroBelow m (D * K) := fun n hn => by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have := antidiagonal.fst_le hp
  rw [h p.1 (by omega), Matrix.zero_mul]

theorem ZeroBelow.pt {m : ℕ} {D : (Op V q)⟦X⟧} (h : ZeroBelow m D) (Z : Finset V) :
    ZeroBelow m (GradedTransport.pt Z D) := fun n hn => by rw [coeff_pt, h n hn, map_zero]

theorem ZeroBelow.mono {m m' : ℕ} {D : (Op V q)⟦X⟧} (h : ZeroBelow m D) (hm : m' ≤ m) :
    ZeroBelow m' D := fun n hn => h n (by omega)

/-- `Ψ` only sees the coefficients below `m` of its argument below the degree `m`. -/
theorem EqBelow.psi {m : ℕ} {A B : (Op V q)⟦X⟧} (h : EqBelow m A B) (I : Finset V)
    (F Ξ : (Op V q)⟦X⟧) : EqBelow m (psi I F Ξ A) (psi I F Ξ B) := by
  rw [eqBelow_iff_zeroBelow] at h ⊢
  rw [← psi_sub, GradedTransport.psi]
  exact ((h.mul_left F).mul_right Ξ).pt I

theorem zeroBelow_avg {m : ℕ} {A : (Op V q)⟦X⟧} (h : ZeroBelow m A) (x : V) (ξx : (Op V q)⟦X⟧) :
    ZeroBelow m (avg x ξx A) := (h.mul_right ξx).pt {x}

theorem zeroBelow_step {m : ℕ} {A : (Op V q)⟦X⟧} (h : ZeroBelow m A) {Fi Fx : (Op V q)⟦X⟧}
    (hK : coeff 0 (1 - Fi * Fx) = 0) (x : V) (ξx : (Op V q)⟦X⟧) :
    ZeroBelow m (step Fi Fx x ξx A) := fun n hn => by
  have h1 := zeroBelow_avg h x ξx
  rw [step, map_add, coeff_mul_eq_zero_of hK (k := m) (fun n hn => by
    rw [map_sub, h n hn, h1 n hn, sub_zero]) n (by omega), add_zero]
  exact h1 n hn

/-- The truncation below the degree `m`. -/
def trunc (m : ℕ) (A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => if n < m then coeff n A else 0

/-- The terms of degree at most `θ`. -/
def lo (θ : ℕ) (A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => if n ≤ θ then coeff n A else 0

/-- The terms of degree above `θ`. -/
def hi (θ : ℕ) (A : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => if θ < n then coeff n A else 0

theorem lo_add_hi (θ : ℕ) (A : (Op V q)⟦X⟧) : lo θ A + hi θ A = A := PowerSeries.ext fun n => by
  rw [map_add, lo, hi, coeff_mk, coeff_mk]
  split_ifs <;> first | omega | simp

theorem eqBelow_trunc (m : ℕ) (A : (Op V q)⟦X⟧) : EqBelow m (trunc m A) A := fun n hn => by
  rw [trunc, coeff_mk, if_pos hn]

theorem zeroBelow_hi (θ : ℕ) (A : (Op V q)⟦X⟧) : ZeroBelow (θ + 1) (hi θ A) := fun n hn => by
  rw [hi, coeff_mk, if_neg (by omega)]

theorem trunc_eq_zero {m : ℕ} {A : (Op V q)⟦X⟧} (h : ZeroBelow m A) : trunc m A = 0 :=
  PowerSeries.ext fun n => by
    rw [trunc, coeff_mk, map_zero]
    split_ifs with hn
    · exact h n hn
    · rfl

/-! ### Supports by depth -/

/-- The sites of depth at most `r`. -/
def ball (dep : V → ℝ) (r : ℝ) : Finset V := univ.filter fun y => dep y ≤ r

theorem mem_ball {dep : V → ℝ} {r : ℝ} {y : V} : y ∈ ball dep r ↔ dep y ≤ r := by simp [ball]

theorem ball_mono (dep : V → ℝ) {r r' : ℝ} (h : r ≤ r') : ball dep r ⊆ ball dep r' := fun y hy => by
  rw [mem_ball] at hy ⊢
  linarith

/-- The coefficient `n` is supported on the sites of depth at most `b n`. -/
def DepBound (dep : V → ℝ) (A : (Op V q)⟦X⟧) (b : ℕ → ℝ) : Prop :=
  ∀ n, SupportedOn (ball dep (b n)) (coeff n A)

theorem DepBound.mono {dep : V → ℝ} {A : (Op V q)⟦X⟧} {b b' : ℕ → ℝ} (h : DepBound dep A b)
    (hb : ∀ n, b n ≤ b' n) : DepBound dep A b' := fun n => (h n).mono (ball_mono dep (hb n))

theorem DepBound.trunc {dep : V → ℝ} {A : (Op V q)⟦X⟧} {b : ℕ → ℝ} (h : DepBound dep A b) (m : ℕ) :
    DepBound dep (GradedTransport.trunc m A) b := fun n => by
  rw [GradedTransport.trunc, coeff_mk]
  split_ifs
  · exact h n
  · exact supportedOn_zero _

theorem DepBound.lo {dep : V → ℝ} {A : (Op V q)⟦X⟧} {b : ℕ → ℝ} (h : DepBound dep A b) (θ : ℕ) :
    DepBound dep (GradedTransport.lo θ A) b := fun n => by
  rw [GradedTransport.lo, coeff_mk]
  split_ifs
  · exact h n
  · exact supportedOn_zero _

theorem DepBound.hi {dep : V → ℝ} {A : (Op V q)⟦X⟧} {b : ℕ → ℝ} (h : DepBound dep A b) (θ : ℕ) :
    DepBound dep (GradedTransport.hi θ A) b := fun n => by
  rw [GradedTransport.hi, coeff_mk]
  split_ifs
  · exact h n
  · exact supportedOn_zero _

/-- **A step keeps a depth bound that dominates the reach of `K`.** The bound `b` is monotone, the
coefficient `d` of `K_x = 1 - Fi Fx` lives at depth at most `dep x + R d`, and `b n` dominates
`r + R (n - m)` for a series without terms below `m`. -/
theorem depBound_step {dep : V → ℝ} {x : V} {ξx Fi Fx : (Op V q)⟦X⟧} (hξs : SSupp {x} ξx)
    (hK0 : coeff 0 (1 - Fi * Fx) = 0) {R : ℕ → ℝ} (hR : Monotone R) (hR0 : ∀ d, 0 ≤ R d)
    (hKs : ∀ d, SupportedOn (ball dep (dep x + R d)) (coeff d (1 - Fi * Fx))) {m : ℕ}
    {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A) {b : ℕ → ℝ} (hb : Monotone b) (hA : DepBound dep A b)
    {r : ℝ} (hxr : dep x ≤ r) (hbr : ∀ n, r + R (n - m) ≤ b n) :
    DepBound dep (step Fi Fx x ξx A) b := by
  have hxb : ∀ n, {x} ⊆ ball dep (b n) := fun n y hy => by
    rw [mem_singleton.mp hy, mem_ball]
    linarith [hbr n, hR0 (n - m)]
  have havg : DepBound dep (avg x ξx A) b := fun n => by
    rw [avg, coeff_pt, coeff_mul, ptrace_apply]
    refine ((SupportedOn.expect ?_ {x}).smul _).mono sdiff_subset
    refine SupportedOn.sum fun p hp => ?_
    have := antidiagonal.fst_le hp
    exact ((hA p.1).mono (ball_mono dep (hb this))).mul ((hξs p.2).mono (hxb n))
  intro n
  rw [step, map_add, coeff_mul]
  refine (havg n).add (SupportedOn.sum fun p hp => ?_)
  rw [mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [h, hK0, Matrix.zero_mul]
    exact supportedOn_zero _
  by_cases h2 : p.2 < m
  · rw [show coeff p.2 (A - avg x ξx A) = 0 by
      rw [map_sub, hA0 p.2 h2, zeroBelow_avg hA0 x ξx p.2 h2, sub_zero], Matrix.mul_zero]
    exact supportedOn_zero _
  refine ((hKs p.1).mono (ball_mono dep ?_)).mul ?_
  · calc dep x + R p.1 ≤ r + R (n - m) := add_le_add hxr (hR (by omega))
      _ ≤ b n := hbr n
  · rw [map_sub (coeff p.2) A (avg x ξx A)]
    exact ((hA p.2).sub (havg p.2)).mono (ball_mono dep (hb (by omega)))

/-- The reach of the steps: `K_x` lives at depth at most `dep x + R d` in degree `d`. -/
def Reach (dep : V → ℝ) (I : Finset V) (Fi : (Op V q)⟦X⟧) (Fx : V → (Op V q)⟦X⟧) (R : ℕ → ℝ) :
    Prop :=
  ∀ x ∈ I, ∀ d, SupportedOn (ball dep (dep x + R d)) (coeff d (1 - Fi * Fx x))

/-- **A sweep keeps a dominating depth bound and the order of vanishing.** -/
theorem depBound_sweep (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ} (hR : Monotone R)
    (hR0 : ∀ d, 0 ≤ R d) (hreach : Reach dep I Fi Fx R) {L : List V} (hL : ∀ x ∈ L, x ∈ I)
    {r : ℝ} (hLr : ∀ x ∈ L, dep x ≤ r) {m : ℕ} {b : ℕ → ℝ} (hb : Monotone b)
    (hbr : ∀ n, r + R (n - m) ≤ b n) {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A)
    (hA : DepBound dep A b) :
    ZeroBelow m (sweep Fi Fx ξ L A) ∧ DepBound dep (sweep Fi Fx ξ L A) b := by
  induction L generalizing A with
  | nil => exact ⟨hA0, hA⟩
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    rw [sweep_cons]
    exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
      (fun y hy => hLr y (List.mem_cons_of_mem x hy))
      (zeroBelow_step hA0 (H.const x hx) x (ξ x))
      (depBound_step (H.supp x hx) (H.const x hx) hR hR0 (hreach x hx) hA0 hb hA
        (hLr x List.mem_cons_self) hbr)

theorem depBound_sweeps (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ} (hR : Monotone R)
    (hR0 : ∀ d, 0 ≤ R d) (hreach : Reach dep I Fi Fx R) {L : List V} (hL : ∀ x ∈ L, x ∈ I)
    {r : ℝ} (hLr : ∀ x ∈ L, dep x ≤ r) {m : ℕ} {b : ℕ → ℝ} (hb : Monotone b)
    (hbr : ∀ n, r + R (n - m) ≤ b n) (k : ℕ) {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A)
    (hA : DepBound dep A b) :
    ZeroBelow m (sweeps Fi Fx ξ L k A) ∧ DepBound dep (sweeps Fi Fx ξ L k A) b := by
  induction k with
  | zero => exact ⟨hA0, hA⟩
  | succ k ih =>
    rw [sweeps, Function.iterate_succ_apply']
    exact depBound_sweep H hR hR0 hreach hL hLr hb hbr ih.1 ih.2

/-- A sweep keeps the order of vanishing (no depth information needed). -/
theorem zeroBelow_sweep (H : SiteData I F Fi Ξ Fx ξ) {L : List V} (hL : ∀ x ∈ L, x ∈ I) {m : ℕ}
    {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A) : ZeroBelow m (sweep Fi Fx ξ L A) := by
  induction L generalizing A with
  | nil => exact hA0
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    rw [sweep_cons]
    exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) (zeroBelow_step hA0 (H.const x hx) x (ξ x))

theorem zeroBelow_sweeps (H : SiteData I F Fi Ξ Fx ξ) {L : List V} (hL : ∀ x ∈ L, x ∈ I) {m : ℕ}
    (k : ℕ) {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A) : ZeroBelow m (sweeps Fi Fx ξ L k A) := by
  induction k with
  | zero => exact hA0
  | succ k ih =>
    rw [sweeps, Function.iterate_succ_apply']
    exact zeroBelow_sweep H hL ih

/-! ### Levels: stopping by degree -/

/-- The levels of the transport (stopping by degree, CHG's design): level `0` is `A₀`, and level
`j + 1` clears `Q (j+1)` (listed by `L (j+1)`) in the terms of degree above `θ j` of level `j`,
by `n₀` sweeps, truncated below `n₀`. -/
def lev (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (L : ℕ → List V) (θ : ℕ → ℕ) (n₀ : ℕ)
    (A₀ : (Op V q)⟦X⟧) : ℕ → (Op V q)⟦X⟧
  | 0 => A₀
  | j + 1 => trunc n₀ (sweeps Fi Fx ξ (L (j + 1)) n₀ (hi (θ j) (lev Fi Fx ξ L θ n₀ A₀ j)))

/-- The kept part: the terms of degree at most `θ j` of the levels `j ≤ N`. -/
def kept (Fi : (Op V q)⟦X⟧) (Fx ξ : V → (Op V q)⟦X⟧) (L : ℕ → List V) (θ : ℕ → ℕ) (n₀ : ℕ)
    (A₀ : (Op V q)⟦X⟧) (N : ℕ) : (Op V q)⟦X⟧ :=
  ∑ j ∈ range (N + 1), lo (θ j) (lev Fi Fx ξ L θ n₀ A₀ j)

theorem psi_zero (I : Finset V) (F Ξ : (Op V q)⟦X⟧) : psi I F Ξ 0 = 0 := by
  rw [psi, mul_zero, zero_mul, pt_zero]

/-- **The identity of the transport modulo `t^n₀`.** If the last kept degree is at least
`n₀ - 1`, then `Ψ(A₀)` and `Ψ` of the kept part agree below `n₀`. -/
theorem psi_kept (H : SiteData I F Fi Ξ Fx ξ) {L : ℕ → List V} (hL : ∀ j, ∀ x ∈ L j, x ∈ I)
    (θ : ℕ → ℕ) (n₀ : ℕ) (A₀ : (Op V q)⟦X⟧) {N : ℕ} (hN : n₀ ≤ θ N + 1) :
    EqBelow n₀ (psi I F Ξ A₀) (psi I F Ξ (kept Fi Fx ξ L θ n₀ A₀ N)) := by
  set A := lev Fi Fx ξ L θ n₀ A₀ with hAdef
  have key : ∀ J, EqBelow n₀ (psi I F Ξ A₀)
      (psi I F Ξ (∑ j ∈ range J, lo (θ j) (A j)) + psi I F Ξ (A J)) := by
    intro J
    induction J with
    | zero =>
      rw [sum_range_zero, psi_zero, zero_add]
      exact EqBelow.refl _ _
    | succ J ih =>
      refine ih.trans ?_
      have e1 : psi I F Ξ (A J) = psi I F Ξ (lo (θ J) (A J)) + psi I F Ξ (hi (θ J) (A J)) := by
        rw [← psi_add, lo_add_hi]
      have e2 : psi I F Ξ (hi (θ J) (A J)) =
          psi I F Ξ (sweeps Fi Fx ξ (L (J + 1)) n₀ (hi (θ J) (A J))) :=
        (psi_sweeps H (hL (J + 1)) n₀ _).symm
      have e3 : EqBelow n₀ (psi I F Ξ (sweeps Fi Fx ξ (L (J + 1)) n₀ (hi (θ J) (A J))))
          (psi I F Ξ (A (J + 1))) := (eqBelow_trunc n₀ _).symm.psi I F Ξ
      rw [e1, e2, sum_range_succ, psi_add, add_assoc]
      exact (EqBelow.refl _ _).add ((EqBelow.refl _ _).add e3)
  refine (key (N + 1)).trans ?_
  have hz : A (N + 1) = 0 := by
    rw [hAdef, lev, ← hAdef]
    exact trunc_eq_zero ((zeroBelow_sweeps H (hL (N + 1)) n₀ (zeroBelow_hi (θ N) (A N))).mono hN)
  rw [hz, psi_zero, add_zero, kept]
  exact EqBelow.refl _ _

/-! ### Products of congruences -/

theorem EqBelow.mul {m : ℕ} {a a' b b' : (Op V q)⟦X⟧} (ha : EqBelow m a a') (hb : EqBelow m b b') :
    EqBelow m (a * b) (a' * b') := by
  rw [eqBelow_iff_zeroBelow] at ha hb ⊢
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]
  intro n hn
  rw [map_add, (ha.mul_right b) n hn, (hb.mul_left a') n hn, add_zero]

/-! ### Inverses of power series -/

/-- The inverse of a power series with constant coefficient one. -/
def sinv (φ : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := PowerSeries.invOfUnit φ 1

theorem mul_sinv {φ : (Op V q)⟦X⟧} (h : coeff 0 φ = 1) : φ * sinv φ = 1 :=
  PowerSeries.mul_invOfUnit φ 1 (by rw [← coeff_zero_eq_constantCoeff_apply, h, Units.val_one])

theorem coeff_zero_sinv (φ : (Op V q)⟦X⟧) : coeff 0 (sinv φ) = 1 := by
  rw [sinv, coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit, inv_one,
    Units.val_one]

theorem sinv_mul {φ : (Op V q)⟦X⟧} (h : coeff 0 φ = 1) : sinv φ * φ = 1 := by
  have h1 := mul_sinv (coeff_zero_sinv φ)
  have h2 : φ = sinv (sinv φ) :=
    calc φ = φ * (sinv φ * sinv (sinv φ)) := by rw [h1, mul_one]
      _ = sinv (sinv φ) := by rw [← mul_assoc, mul_sinv h, one_mul]
  calc sinv φ * φ = sinv φ * sinv (sinv φ) := congrArg (sinv φ * ·) h2
    _ = 1 := h1

/-- A right inverse of a series on `Z` with constant coefficient one is on `Z`. -/
theorem sSupp_of_mul_eq_one {Z : Finset V} {φ ψ : (Op V q)⟦X⟧} (h : φ * ψ = 1) (h0 : coeff 0 φ = 1)
    (hφ : SSupp Z φ) : SSupp Z ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have e := congrArg (coeff 0) h
      rw [coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, h0, Matrix.one_mul, coeff_one,
        if_pos rfl] at e
      rw [e]
      exact SupportedOn.one _
    · have e := congrArg (coeff (n + 1)) h
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, h0, Matrix.one_mul, coeff_one,
        if_neg (Nat.succ_ne_zero n)] at e
      rw [eq_neg_of_add_eq_zero_left e]
      refine (SupportedOn.sum fun p hp => ?_).neg
      have := antidiagonal.snd_le hp
      exact (hφ _).mul (ih p.2 (by omega))

theorem SSupp.sinv {Z : Finset V} {φ : (Op V q)⟦X⟧} (h0 : coeff 0 φ = 1) (h : SSupp Z φ) :
    SSupp Z (sinv φ) := sSupp_of_mul_eq_one (mul_sinv h0) h0 h

theorem eqBelow_sinv_one {m : ℕ} {φ : (Op V q)⟦X⟧} (h0 : coeff 0 φ = 1) (h : EqBelow m φ 1) :
    EqBelow m (sinv φ) 1 := by
  rw [eqBelow_iff_zeroBelow] at h ⊢
  have e : sinv φ - 1 = -(sinv φ * (φ - 1)) := by
    rw [mul_sub, sinv_mul h0, mul_one, neg_sub]
  rw [e]
  intro n hn
  rw [map_neg, (h.mul_left (sinv φ)) n hn, neg_zero]

end Series

/-! ### Graded gates -/

section GradedGates
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

theorem EqBelow.adj {m : ℕ} {a b : (Op V q)⟦X⟧} (h : EqBelow m a b) :
    EqBelow m (Graded.adj a) (Graded.adj b) := fun n hn => by
  rw [Graded.coeff_adj, Graded.coeff_adj, h n hn]

theorem SSupp.adj {Z : Finset V} {φ : (Op V q)⟦X⟧} (h : SSupp Z φ) : SSupp Z (Graded.adj φ) :=
  fun n => by rw [Graded.coeff_adj]; exact (h n).conjTranspose

theorem adj_one : Graded.adj (1 : (Op V q)⟦X⟧) = 1 := PowerSeries.ext fun n => by
  rw [Graded.coeff_adj, coeff_one]
  split_ifs
  · exact conjTranspose_one
  · exact conjTranspose_zero

theorem adj_adj (φ : (Op V q)⟦X⟧) : Graded.adj (Graded.adj φ) = φ := PowerSeries.ext fun n => by
  rw [Graded.coeff_adj, Graded.coeff_adj, conjTranspose_conjTranspose]

variable {E : Type*} (gate : E → Gate V q) (dg : E → ℕ)

/-- The graded gate `1 + t^(dg e) (g_e - 1)`. -/
def gS (e : E) : (Op V q)⟦X⟧ := 1 + monomial (dg e) ((gate e).op - 1)

/-- The graded ordered product `∏ g_e(t)`. -/
def gpS (l : List E) : (Op V q)⟦X⟧ := (l.map (gS gate dg)).prod

/-- The inverse of the graded ordered product. -/
def giS (l : List E) : (Op V q)⟦X⟧ := (l.reverse.map fun e => sinv (gS gate dg e)).prod

/-- The graded ratio `F' F⁻¹` of the Gram matrices with and without the gates not kept. -/
def rS (keep : E → Bool) (l : List E) : (Op V q)⟦X⟧ :=
  Graded.adj (gpS gate dg (l.filter keep)) * (gpS gate dg (l.filter keep) * giS gate dg l) *
    Graded.adj (giS gate dg l)

variable {gate dg}

theorem coeff_zero_gS {e : E} (h : 1 ≤ dg e) : coeff 0 (gS gate dg e) = 1 := by
  rw [gS, map_add, coeff_one, if_pos rfl, coeff_monomial, if_neg (by omega), add_zero]

theorem sSupp_gS (e : E) : SSupp (gate e).supp (gS gate dg e) := fun n => by
  rw [gS, map_add, coeff_monomial]
  refine (SSupp.one n).add ?_
  split_ifs
  · exact (gate e).supp_op.sub (SupportedOn.one _)
  · exact supportedOn_zero _

theorem sSupp_sinv_gS {e : E} (h : 1 ≤ dg e) : SSupp (gate e).supp (sinv (gS gate dg e)) :=
  (sSupp_gS e).sinv (coeff_zero_gS h)

theorem gpS_nil : gpS gate dg [] = 1 := rfl

theorem giS_nil : giS gate dg [] = 1 := rfl

theorem gpS_cons (e : E) (l : List E) : gpS gate dg (e :: l) = gS gate dg e * gpS gate dg l := by
  rw [gpS, List.map_cons, List.prod_cons, gpS]

theorem giS_cons (e : E) (l : List E) :
    giS gate dg (e :: l) = giS gate dg l * sinv (gS gate dg e) := by
  rw [giS, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, giS]

theorem giS_mul_gpS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) : giS gate dg l * gpS gate dg l = 1 := by
  induction l with
  | nil => rw [giS_nil, gpS_nil, one_mul]
  | cons e l ih =>
    rw [giS_cons, gpS_cons, show giS gate dg l * sinv (gS gate dg e) * (gS gate dg e * gpS gate dg l) =
      giS gate dg l * (sinv (gS gate dg e) * gS gate dg e) * gpS gate dg l by noncomm_ring,
      sinv_mul (coeff_zero_gS (hdg e List.mem_cons_self)), mul_one,
      ih fun e' he' => hdg e' (List.mem_cons_of_mem e he')]

theorem gpS_mul_giS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) : gpS gate dg l * giS gate dg l = 1 := by
  induction l with
  | nil => rw [giS_nil, gpS_nil, one_mul]
  | cons e l ih =>
    rw [giS_cons, gpS_cons, show gS gate dg e * gpS gate dg l * (giS gate dg l * sinv (gS gate dg e)) =
      gS gate dg e * (gpS gate dg l * giS gate dg l) * sinv (gS gate dg e) by noncomm_ring,
      ih fun e' he' => hdg e' (List.mem_cons_of_mem e he'), mul_one,
      mul_sinv (coeff_zero_gS (hdg e List.mem_cons_self))]

theorem coeff_zero_gpS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) : coeff 0 (gpS gate dg l) = 1 := by
  induction l with
  | nil => rw [gpS_nil, coeff_one, if_pos rfl]
  | cons e l ih =>
    rw [gpS_cons, coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      coeff_zero_gS (hdg e List.mem_cons_self), ih fun e' he' => hdg e' (List.mem_cons_of_mem e he'),
      Matrix.one_mul]

theorem coeff_zero_giS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) : coeff 0 (giS gate dg l) = 1 := by
  have e := congrArg (coeff 0) (giS_mul_gpS (gate := gate) hdg)
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, coeff_zero_gpS hdg, Matrix.mul_one,
    coeff_one, if_pos rfl] at e
  exact e

/-! ### The graded cone lemma -/

/-- One step of a cone for power series. -/
theorem sSupp_step {g : Gate V q} {Z : Finset V} {M a b : (Op V q)⟦X⟧} (hM : SSupp Z M)
    (ha : SSupp g.supp a) (hb : SSupp g.supp b) (h : Disjoint g.supp Z → a * b = 1 ∨ g.supp ⊆ Z) :
    SSupp (cone [g] Z) (a * M * b) := by
  rw [cone]
  split_ifs with hd
  · rcases h hd with h1 | h1
    · rw [ha.comm hM hd, mul_assoc, h1, mul_one]
      exact hM
    · exact ((ha.mono h1).mul hM).mul (hb.mono h1)
  · exact ((ha.mono subset_union_right).mul (hM.mono subset_union_left)).mul
      (hb.mono subset_union_right)

/-- In `G' G⁻¹` the gates outside the backward cone of the deleted gates cancel (graded). -/
theorem sSupp_inner {keep : E → Bool} {Z : Finset V} (l : List E) (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (h : Sourced gate keep l Z) :
    SSupp (cone (l.map gate).reverse Z) (gpS gate dg (l.filter keep) * giS gate dg l) := by
  induction l with
  | nil =>
    rw [List.filter_nil, gpS_nil, giS_nil, one_mul]
    exact SSupp.one
  | cons e l ih =>
    have ih' := ih (fun e' he' => hdg e' (List.mem_cons_of_mem e he'))
      fun e' he' => h e' (List.mem_cons_of_mem e he')
    have he := hdg e List.mem_cons_self
    rw [List.map_cons, List.reverse_cons, cone_append, giS_cons]
    cases hk : keep e with
    | true =>
      rw [List.filter_cons_of_pos hk, gpS_cons, show gS gate dg e * gpS gate dg (l.filter keep) *
        (giS gate dg l * sinv (gS gate dg e)) = gS gate dg e * (gpS gate dg (l.filter keep) *
          giS gate dg l) * sinv (gS gate dg e) by simp only [mul_assoc]]
      exact sSupp_step ih' (sSupp_gS e) (sSupp_sinv_gS he) fun _ => .inl (mul_sinv (coeff_zero_gS he))
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk]), ← mul_assoc,
        ← one_mul (gpS gate dg (l.filter keep) * giS gate dg l)]
      refine sSupp_step ih' SSupp.one (sSupp_sinv_gS he) fun hd => .inr ?_
      rcases h e List.mem_cons_self hk with h1 | h1
      · exact absurd (hd.mono_right (subset_cone _ Z)) h1
      · exact h1.trans (subset_cone _ Z)

theorem sSupp_outer {keep : E → Bool} (l : List E) (hdg : ∀ e ∈ l, 1 ≤ dg e) {Z : Finset V}
    {M : (Op V q)⟦X⟧} (hM : SSupp Z M) (h : Sourced gate keep l Z) :
    SSupp (cone (l.map gate) Z)
      (Graded.adj (gpS gate dg (l.filter keep)) * M * Graded.adj (giS gate dg l)) := by
  induction l generalizing Z M with
  | nil =>
    rw [List.filter_nil, gpS_nil, giS_nil, adj_one, one_mul, mul_one]
    exact hM
  | cons e l ih =>
    have h0 : Sourced gate keep l Z := fun e' he' => h e' (List.mem_cons_of_mem e he')
    have hdg' : ∀ e' ∈ l, 1 ≤ dg e' := fun e' he' => hdg e' (List.mem_cons_of_mem e he')
    have he := hdg e List.mem_cons_self
    have h1 : cone ((e :: l).map gate) Z = cone (l.map gate) (cone [gate e] Z) := by
      rw [← cone_append]; rfl
    have h2 : Graded.adj (gS gate dg e) * Graded.adj (sinv (gS gate dg e)) = 1 := by
      rw [← Graded.adj_mul, sinv_mul (coeff_zero_gS he), adj_one]
    rw [h1, giS_cons, Graded.adj_mul]
    cases hk : keep e with
    | true =>
      rw [List.filter_cons_of_pos hk, gpS_cons, Graded.adj_mul, show
        Graded.adj (gpS gate dg (l.filter keep)) * Graded.adj (gS gate dg e) * M *
          (Graded.adj (sinv (gS gate dg e)) * Graded.adj (giS gate dg l)) =
        Graded.adj (gpS gate dg (l.filter keep)) * (Graded.adj (gS gate dg e) * M *
          Graded.adj (sinv (gS gate dg e))) * Graded.adj (giS gate dg l) by simp only [mul_assoc]]
      exact ih hdg' (sSupp_step hM (sSupp_gS e).adj (sSupp_sinv_gS he).adj fun _ => .inl h2)
        (h0.mono (subset_cone _ Z))
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk]), show
        Graded.adj (gpS gate dg (l.filter keep)) * M *
          (Graded.adj (sinv (gS gate dg e)) * Graded.adj (giS gate dg l)) =
        Graded.adj (gpS gate dg (l.filter keep)) * (1 * M * Graded.adj (sinv (gS gate dg e))) *
          Graded.adj (giS gate dg l) by simp only [mul_assoc, one_mul]]
      exact ih hdg' (sSupp_step hM SSupp.one (sSupp_sinv_gS he).adj
        fun hd => .inr ((h e List.mem_cons_self hk).resolve_left (not_not.mpr hd)))
        (h0.mono (subset_cone _ Z))

/-- **The graded ratio is supported in the forward cone of the backward cone of the source.** -/
theorem sSupp_rS {keep : E → Bool} {Z : Finset V} (l : List E) (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (h : Sourced gate keep l Z) :
    SSupp (cone (l.map gate) (cone (l.map gate).reverse Z)) (rS gate dg keep l) :=
  sSupp_outer l hdg (sSupp_inner l hdg h) (h.mono (subset_cone _ Z))

/-! ### Degree truncation: the coefficient `d` only sees the gates of degree at most `d` -/

theorem eqBelow_gS_one {m : ℕ} {e : E} (h : m ≤ dg e) : EqBelow m (gS gate dg e) 1 := fun n hn => by
  rw [gS, map_add, coeff_monomial, if_neg (by omega), add_zero]

theorem eqBelow_gpS_filter {m : ℕ} (l : List E) :
    EqBelow m (gpS gate dg l) (gpS gate dg (l.filter fun e => dg e < m)) := by
  induction l with
  | nil => exact EqBelow.refl _ _
  | cons e l ih =>
    by_cases he : dg e < m
    · rw [List.filter_cons_of_pos (by simpa using he), gpS_cons, gpS_cons]
      exact (EqBelow.refl _ _).mul ih
    · rw [List.filter_cons_of_neg (by simpa using he), gpS_cons]
      simpa using (eqBelow_gS_one (gate := gate) (dg := dg) (m := m) (e := e) (by omega)).mul ih

theorem eqBelow_giS_filter {m : ℕ} (l : List E) (hdg : ∀ e ∈ l, 1 ≤ dg e) :
    EqBelow m (giS gate dg l) (giS gate dg (l.filter fun e => dg e < m)) := by
  induction l with
  | nil => exact EqBelow.refl _ _
  | cons e l ih =>
    have ih' := ih fun e' he' => hdg e' (List.mem_cons_of_mem e he')
    have he1 := hdg e List.mem_cons_self
    by_cases he : dg e < m
    · rw [List.filter_cons_of_pos (by simpa using he), giS_cons, giS_cons]
      exact ih'.mul (EqBelow.refl _ _)
    · rw [List.filter_cons_of_neg (by simpa using he), giS_cons]
      simpa using ih'.mul (eqBelow_sinv_one (coeff_zero_gS he1) (eqBelow_gS_one (gate := gate)
        (m := m) (e := e) (by omega)))

theorem filter_filter_comm (l : List E) (p r : E → Bool) :
    (l.filter p).filter r = (l.filter r).filter p := by
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun e _ => Bool.and_comm _ _

/-- **Degree truncation of the graded ratio.** -/
theorem eqBelow_rS_filter {m : ℕ} (keep : E → Bool) (l : List E) (hdg : ∀ e ∈ l, 1 ≤ dg e) :
    EqBelow m (rS gate dg keep l) (rS gate dg keep (l.filter fun e => dg e < m)) := by
  have h1 : EqBelow m (gpS gate dg (l.filter keep))
      (gpS gate dg ((l.filter fun e => dg e < m).filter keep)) := by
    rw [filter_filter_comm]
    exact eqBelow_gpS_filter _
  have h2 := eqBelow_giS_filter (gate := gate) (m := m) l hdg
  exact (h1.adj.mul (h1.mul h2)).mul h2.adj

/-! ### Graded Gram matrices -/

variable (gate dg) in
/-- The graded Gram matrix `G♯ G` of a list, `G♯` with the adjoint coefficients. -/
def gramS (l : List E) : (Op V q)⟦X⟧ := Graded.adj (gpS gate dg l) * gpS gate dg l

variable (gate dg) in
/-- The inverse `G⁻¹ (G♯)⁻¹` of the graded Gram matrix. -/
def gramInvS (l : List E) : (Op V q)⟦X⟧ := giS gate dg l * Graded.adj (giS gate dg l)

theorem gramS_mul_gramInvS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) :
    gramS gate dg l * gramInvS gate dg l = 1 := by
  rw [gramS, gramInvS, show Graded.adj (gpS gate dg l) * gpS gate dg l *
    (giS gate dg l * Graded.adj (giS gate dg l)) = Graded.adj (gpS gate dg l) *
      (gpS gate dg l * giS gate dg l) * Graded.adj (giS gate dg l) by noncomm_ring,
    gpS_mul_giS hdg, mul_one, ← Graded.adj_mul, giS_mul_gpS hdg, adj_one]

theorem adj_gramS (l : List E) : Graded.adj (gramS gate dg l) = gramS gate dg l := by
  rw [gramS, Graded.adj_mul, adj_adj]

theorem adj_gramInvS (l : List E) : Graded.adj (gramInvS gate dg l) = gramInvS gate dg l := by
  rw [gramInvS, Graded.adj_mul, adj_adj]

theorem rS_eq (keep : E → Bool) (l : List E) :
    rS gate dg keep l = gramS gate dg (l.filter keep) * gramInvS gate dg l := by
  rw [rS, gramS, gramInvS]
  noncomm_ring

theorem gramInvS_mul_gramS (keep : E → Bool) (l : List E) :
    gramInvS gate dg l * gramS gate dg (l.filter keep) = Graded.adj (rS gate dg keep l) := by
  rw [rS_eq, Graded.adj_mul, adj_gramS, adj_gramInvS]

theorem coeff_zero_gramS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) : coeff 0 (gramS gate dg l) = 1 := by
  rw [gramS, coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, Graded.coeff_adj,
    coeff_zero_gpS hdg, conjTranspose_one, Matrix.one_mul]

theorem coeff_zero_gramInvS {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e) :
    coeff 0 (gramInvS gate dg l) = 1 := by
  rw [gramInvS, coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, Graded.coeff_adj,
    coeff_zero_giS hdg, conjTranspose_one, Matrix.one_mul]

theorem sSupp_gpS {Z : Finset V} {l : List E} (h : ∀ e ∈ l, (gate e).supp ⊆ Z) :
    SSupp Z (gpS gate dg l) := by
  induction l with
  | nil => exact SSupp.one
  | cons e l ih =>
    rw [gpS_cons]
    exact ((sSupp_gS e).mono (h e List.mem_cons_self)).mul
      (ih fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem sSupp_gramS {Z : Finset V} {l : List E} (h : ∀ e ∈ l, (gate e).supp ⊆ Z) :
    SSupp Z (gramS gate dg l) := (sSupp_gpS h).adj.mul (sSupp_gpS h)

/-- The Gram matrix of the gates that miss `x` acts trivially at `x`. -/
theorem sSupp_gramS_miss (x : V) (l : List E) :
    SSupp {x}ᶜ (gramS gate dg (l.filter fun e => decide (x ∉ (gate e).supp))) :=
  sSupp_gramS fun e he y hy => by
    have hx : x ∉ (gate e).supp := by simpa using (List.mem_filter.mp he).2
    rw [mem_compl, mem_singleton]
    rintro rfl
    exact hx hy

/-! ### The reach of the graded ratios (graded cone lemma with `WeakList`) -/

/-- The coefficient `d` of `1 - F⁻¹ F'` is the one of the gates of degree at most `d`, and it lives
in the forward cone of the backward cone of the source through these gates. -/
theorem supportedOn_coeff_one_sub {keep : E → Bool} {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (d : ℕ) {Z : Finset V} (hZ : Sourced gate keep (l.filter fun e => dg e < d + 1) Z) :
    SupportedOn (cone ((l.filter fun e => dg e < d + 1).map gate)
      (cone ((l.filter fun e => dg e < d + 1).map gate).reverse Z))
      (coeff d (1 - gramInvS gate dg l * gramS gate dg (l.filter keep))) := by
  have hdg' : ∀ e ∈ l.filter (fun e => dg e < d + 1), 1 ≤ dg e :=
    fun e he => hdg e (List.mem_of_mem_filter he)
  rw [gramInvS_mul_gramS, map_sub, Graded.coeff_adj,
    eqBelow_rS_filter (m := d + 1) keep l hdg d (Nat.lt_succ_self d)]
  refine SupportedOn.sub ?_ (sSupp_rS _ hdg' hZ d).conjTranspose
  rw [coeff_one]
  split_ifs
  · exact SupportedOn.one _
  · exact supportedOn_zero _

theorem supportedOn_coeff_sub_one {keep : E → Bool} {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (d : ℕ) {Z : Finset V} (hZ : Sourced gate keep (l.filter fun e => dg e < d + 1) Z) :
    SupportedOn (cone ((l.filter fun e => dg e < d + 1).map gate)
      (cone ((l.filter fun e => dg e < d + 1).map gate).reverse Z))
      (coeff d (gramInvS gate dg l * gramS gate dg (l.filter keep) - 1)) := by
  have h := (supportedOn_coeff_one_sub hdg d hZ).neg
  rwa [← map_neg, neg_sub] at h

variable {dist : V → V → ℕ} {C c : ℝ} {X : ℕ} {len : E → ℕ}

/-- **The reach of the graded ratio.** If the gates of degree at most `d` have lengths at most
`w d ≥ 1`, then the coefficient `d` lives within `2 C max(X^(1/8), w d)` of the source. -/
theorem WeakList.supportedOn_coeff_ratio {l : List E} (H : WeakList dist C c X gate len l)
    (tri : ∀ x y z, dist x z ≤ dist x y + dist y z) (hdg : ∀ e ∈ l, 1 ≤ dg e) {w : ℕ → ℕ}
    (hw : ∀ d, 1 ≤ w d) (hlen : ∀ e ∈ l, ∀ d, dg e ≤ d → len e ≤ w d) {keep : E → Bool} (d : ℕ)
    {Z : Finset V} (hZ : Sourced gate keep (l.filter fun e => dg e < d + 1) Z) :
    SupportedOn (near dist Z (2 * C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (w d)))
      (coeff d (gramInvS gate dg l * gramS gate dg (l.filter keep) - 1)) := by
  set l' := l.filter fun e => dg e < d + 1
  have hl' : l'.Sublist l := List.filter_sublist
  have hlen' : ∀ e ∈ l', len e ≤ w d := fun e he => by
    have := List.mem_filter.mp he
    exact hlen e this.1 d (by simpa [Nat.lt_succ_iff] using this.2)
  refine (supportedOn_coeff_sub_one hdg d hZ).mono ((H.cone_subset (w d) (hw d) l' hl' hlen' _).trans ?_)
  refine (near_mono (H.cone_reverse_subset (w d) (hw d) l' hl' hlen' Z) le_rfl).trans
    ((near_near tri _ _ _).trans (near_mono (subset_refl Z) (le_of_eq (by ring))))

end GradedGates

/-! ### Supports of the levels, and the identity of the transport -/

section LevelSupports
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The depth bound of the levels: `bnd 0 = b₀`, and level `j + 1` adds the reach `R` of the steps
at the sites of depth at most `r (j + 1)`, for the terms of degree above `θ j`. -/
def bnd (b₀ r R : ℕ → ℝ) (θ : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | j + 1 => fun n => max (bnd b₀ r R θ j n) (r (j + 1) + R (n - (θ j + 1)))

theorem bnd_mono {b₀ r R : ℕ → ℝ} {θ : ℕ → ℕ} (hb₀ : Monotone b₀) (hR : Monotone R) :
    ∀ j, Monotone (bnd b₀ r R θ j)
  | 0 => hb₀
  | j + 1 => fun n n' h => max_le_max (bnd_mono hb₀ hR j h)
      (add_le_add le_rfl (hR (Nat.sub_le_sub_right h _)))

theorem bnd_le {b₀ r R : ℕ → ℝ} {θ : ℕ → ℕ} (hr : Monotone r) (hR : Monotone R) :
    ∀ j n, bnd b₀ r R θ j n ≤ max (b₀ n) (r j + R n)
  | 0, n => le_max_left _ _
  | j + 1, n => max_le ((bnd_le hr hR j n).trans (max_le_max le_rfl
      (add_le_add (hr (Nat.le_succ j)) le_rfl)))
      (le_max_of_le_right (add_le_add le_rfl (hR (Nat.sub_le n (θ j + 1)))))

variable {I : Finset V} {F Fi Ξ : (Op V q)⟦X⟧} {Fx ξ : V → (Op V q)⟦X⟧}

/-- **The depth bounds of the levels.** -/
theorem depBound_lev (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ} (hR : Monotone R)
    (hR0 : ∀ d, 0 ≤ R d) (hreach : Reach dep I Fi Fx R) {L : ℕ → List V}
    (hL : ∀ j, ∀ x ∈ L j, x ∈ I) {r : ℕ → ℝ} (hLr : ∀ j, ∀ x ∈ L j, dep x ≤ r j) (θ : ℕ → ℕ)
    (n₀ : ℕ) {A₀ : (Op V q)⟦X⟧} {b₀ : ℕ → ℝ} (hb₀ : Monotone b₀) (hA₀ : DepBound dep A₀ b₀) :
    ∀ j, DepBound dep (lev Fi Fx ξ L θ n₀ A₀ j) (bnd b₀ r R θ j)
  | 0 => hA₀
  | j + 1 => by
    have ih := depBound_lev H hR hR0 hreach hL hLr θ n₀ hb₀ hA₀ j
    have h1 := depBound_sweeps H hR hR0 hreach (hL (j + 1)) (hLr (j + 1)) (m := θ j + 1)
      (b := bnd b₀ r R θ (j + 1)) (bnd_mono hb₀ hR (j + 1)) (fun n => le_max_right _ _) n₀
      (zeroBelow_hi _ _) ((ih.hi (θ j)).mono fun n => le_max_left _ _)
    exact h1.2.trunc n₀

/-- **The supports of the kept part.** -/
theorem supportedOn_coeff_kept (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ}
    (hR : Monotone R) (hR0 : ∀ d, 0 ≤ R d) (hreach : Reach dep I Fi Fx R) {L : ℕ → List V}
    (hL : ∀ j, ∀ x ∈ L j, x ∈ I) {r : ℕ → ℝ} (hr : Monotone r) (hLr : ∀ j, ∀ x ∈ L j, dep x ≤ r j)
    (θ : ℕ → ℕ) (n₀ : ℕ) {A₀ : (Op V q)⟦X⟧} {b₀ : ℕ → ℝ} (hb₀ : Monotone b₀)
    (hA₀ : DepBound dep A₀ b₀) (N n : ℕ) :
    SupportedOn (ball dep (max (b₀ n) (r N + R n))) (coeff n (kept Fi Fx ξ L θ n₀ A₀ N)) := by
  rw [kept, map_sum]
  refine SupportedOn.sum fun j hj => ?_
  refine ((depBound_lev H hR hR0 hreach hL hLr θ n₀ hb₀ hA₀ j).lo (θ j) n).mono (ball_mono dep ?_)
  exact (bnd_le hr hR j n).trans (max_le_max le_rfl
    (add_le_add (hr (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl))

/-- The kept part has no terms of degree `n₀` or more if `θ 0 < n₀`. -/
theorem coeff_kept_eq_zero (θ : ℕ → ℕ) {n₀ : ℕ} (h0 : θ 0 < n₀) (L : ℕ → List V) (A₀ : (Op V q)⟦X⟧)
    (N : ℕ) {n : ℕ} (hn : n₀ ≤ n) : coeff n (kept Fi Fx ξ L θ n₀ A₀ N) = 0 := by
  rw [kept, map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [lo, coeff_mk]
  split_ifs with h
  · rcases j with _ | j
    · omega
    · rw [lev, trunc, coeff_mk, if_neg (by omega)]
  · rfl

/-- **The identity of the transport.** For the Gram matrix `Fm` without the marked gates and
`A₀ = Fi Fm - 1`: `Tr_I(Fm Ξ)` and `Tr_I(F (1 + B) Ξ)` agree below the degree `n₀`, where `B` is the
kept part of the levels. -/
theorem transport_identity (H : SiteData I F Fi Ξ Fx ξ) {L : ℕ → List V} (hL : ∀ j, ∀ x ∈ L j, x ∈ I)
    (θ : ℕ → ℕ) (n₀ : ℕ) (Fm : (Op V q)⟦X⟧) {N : ℕ} (hN : n₀ ≤ θ N + 1) :
    EqBelow n₀ (pt I (Fm * Ξ)) (pt I (F * (1 + kept Fi Fx ξ L θ n₀ (Fi * Fm - 1) N) * Ξ)) := by
  have h := psi_kept H hL θ n₀ (Fi * Fm - 1) hN
  have e1 : psi I F Ξ (Fi * Fm - 1) = pt I (Fm * Ξ) - pt I (F * Ξ) := by
    rw [psi, show F * (Fi * Fm - 1) * Ξ = (F * Fi) * Fm * Ξ - F * Ξ by noncomm_ring, H.inv, one_mul,
      pt_sub]
  have e2 : pt I (F * (1 + kept Fi Fx ξ L θ n₀ (Fi * Fm - 1) N) * Ξ) =
      pt I (F * Ξ) + psi I F Ξ (kept Fi Fx ξ L θ n₀ (Fi * Fm - 1) N) := by
    rw [psi, ← pt_add, mul_add, mul_one, add_mul]
  rw [e1] at h
  rw [e2]
  intro n hn
  have := h n hn
  rw [map_sub] at this
  rw [map_add, ← this]
  abel

/-! ### Travel: terms of low degree cannot leave the neighborhood of the source -/

/-- **A step keeps a depth bound that is closed under the reach of `K`** (`b i + R d ≤ b (i + d)`),
at every site, also far from the support: where the operator is trivial, the step changes
nothing. -/
theorem depBound_step_travel {dep : V → ℝ} {x : V} {ξx Fi Fx : (Op V q)⟦X⟧} (hξ : pt {x} ξx = 1)
    (hξs : SSupp {x} ξx) (hK0 : coeff 0 (1 - Fi * Fx) = 0) {R : ℕ → ℝ}
    (hKs : ∀ d, SupportedOn (ball dep (dep x + R d)) (coeff d (1 - Fi * Fx))) {b : ℕ → ℝ}
    (hb : Monotone b) (hbR : ∀ i d, 1 ≤ d → b i + R d ≤ b (i + d)) {A : (Op V q)⟦X⟧}
    (hA : DepBound dep A b) : DepBound dep (step Fi Fx x ξx A) b := by
  have havg : DepBound dep (avg x ξx A) b := fun n => by
    rw [avg, coeff_pt, coeff_mul, ptrace_apply]
    have hs : SupportedOn (ball dep (b n) ∪ {x})
        (∑ p ∈ antidiagonal n, coeff p.1 A * coeff p.2 ξx) := by
      refine SupportedOn.sum fun p hp => ?_
      have := antidiagonal.fst_le hp
      exact ((hA p.1).mono ((ball_mono dep (hb this)).trans subset_union_left)).mul
        ((hξs p.2).mono subset_union_right)
    refine ((hs.expect {x}).smul _).mono ?_
    intro y hy
    rw [mem_sdiff, mem_union, mem_singleton] at hy
    exact hy.1.resolve_right hy.2
  intro n
  rw [step, map_add, coeff_mul]
  refine (havg n).add (SupportedOn.sum fun p hp => ?_)
  rw [mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [h, hK0, Matrix.zero_mul]
    exact supportedOn_zero _
  by_cases hx : dep x ≤ b p.2
  · refine ((hKs p.1).mono (ball_mono dep ?_)).mul ?_
    · calc dep x + R p.1 ≤ b p.2 + R p.1 := by linarith
        _ ≤ b (p.2 + p.1) := hbR _ _ h
        _ = b n := by rw [← hp, add_comm]
    · rw [map_sub (coeff p.2) A (avg x ξx A)]
      exact ((hA p.2).sub (havg p.2)).mono (ball_mono dep (hb (by omega)))
  · -- the operator is trivial at `x` up to the degree `p.2`, so `A - E_x A` vanishes there
    have htriv : ∀ k < p.2 + 1, SupportedOn {x}ᶜ (coeff k A) := fun k hk => by
      refine (hA k).mono fun y hy => ?_
      rw [mem_compl, mem_singleton]
      rintro rfl
      rw [mem_ball] at hy
      exact hx (hy.trans (hb (by omega)))
    rw [show coeff p.2 (A - avg x ξx A) = 0 by
      rw [map_sub, coeff_avg_of_triv hξ htriv (Nat.lt_succ_self _), sub_self], Matrix.mul_zero]
    exact supportedOn_zero _

variable {I : Finset V} {F Fi Ξ : (Op V q)⟦X⟧} {Fx ξ : V → (Op V q)⟦X⟧}

theorem depBound_sweep_travel (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ}
    (hreach : Reach dep I Fi Fx R) {L : List V} (hL : ∀ x ∈ L, x ∈ I) {b : ℕ → ℝ} (hb : Monotone b)
    (hbR : ∀ i d, 1 ≤ d → b i + R d ≤ b (i + d)) {A : (Op V q)⟦X⟧} (hA : DepBound dep A b) :
    DepBound dep (sweep Fi Fx ξ L A) b := by
  induction L generalizing A with
  | nil => exact hA
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    rw [sweep_cons]
    exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
      (depBound_step_travel (H.tr x hx) (H.supp x hx) (H.const x hx) (hreach x hx) hb hbR hA)

theorem depBound_sweeps_travel (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ}
    (hreach : Reach dep I Fi Fx R) {L : List V} (hL : ∀ x ∈ L, x ∈ I) {b : ℕ → ℝ} (hb : Monotone b)
    (hbR : ∀ i d, 1 ≤ d → b i + R d ≤ b (i + d)) (k : ℕ) {A : (Op V q)⟦X⟧} (hA : DepBound dep A b) :
    DepBound dep (sweeps Fi Fx ξ L k A) b := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [sweeps, Function.iterate_succ_apply']
    exact depBound_sweep_travel H hreach hL hb hbR ih

/-- **Travel bound for all levels.** -/
theorem depBound_lev_travel (H : SiteData I F Fi Ξ Fx ξ) {dep : V → ℝ} {R : ℕ → ℝ}
    (hreach : Reach dep I Fi Fx R) {L : ℕ → List V} (hL : ∀ j, ∀ x ∈ L j, x ∈ I) (θ : ℕ → ℕ)
    (n₀ : ℕ) {A₀ : (Op V q)⟦X⟧} {b : ℕ → ℝ} (hb : Monotone b)
    (hbR : ∀ i d, 1 ≤ d → b i + R d ≤ b (i + d)) (hA₀ : DepBound dep A₀ b) :
    ∀ j, DepBound dep (lev Fi Fx ξ L θ n₀ A₀ j) b
  | 0 => hA₀
  | j + 1 => (depBound_sweeps_travel H hreach (hL (j + 1)) hb hbR n₀
      ((depBound_lev_travel H hreach hL θ n₀ hb hbR hA₀ j).hi (θ j))).trunc n₀

/-- An operator that is trivial at every site of `Q` is supported on the complement of `Q`. -/
theorem supportedOn_compl_of_forall {Q : Finset V} {A : Op V q} (h : ∀ x ∈ Q, SupportedOn {x}ᶜ A) :
    SupportedOn Qᶜ A := by
  induction Q using Finset.induction_on with
  | empty => simpa using SupportedOn.univ A
  | insert a s ha ih =>
    rw [show (insert a s)ᶜ = {a}ᶜ ∩ sᶜ by ext; simp]
    exact (h a (mem_insert_self a s)).inter (ih fun y hy => h y (mem_insert_of_mem hy))

/-- **The cleared levels are trivial on the cleared sets.** -/
theorem supportedOn_coeff_lev (H : SiteData I F Fi Ξ Fx ξ) {Q : ℕ → Finset V} (hQ : ∀ j, Q j ⊆ I)
    {L : ℕ → List V} (hL : ∀ j, ∀ x ∈ L j, x ∈ Q j) (hLQ : ∀ j, ∀ x ∈ Q j, x ∈ L j) (θ : ℕ → ℕ)
    (n₀ : ℕ) (A₀ : (Op V q)⟦X⟧) (j n : ℕ) :
    SupportedOn (Q (j + 1))ᶜ (coeff n (lev Fi Fx ξ L θ n₀ A₀ (j + 1))) := by
  rw [lev, trunc, coeff_mk]
  split_ifs with hn
  · exact supportedOn_compl_of_forall fun x hx => sweeps_trivBelow H (hQ (j + 1)) (hL (j + 1))
      (hLQ (j + 1)) n₀ (hi (θ j) (lev Fi Fx ξ L θ n₀ A₀ j)) x hx n hn
  · exact supportedOn_zero _

end LevelSupports

/-! ### Product inputs -/

section Inputs
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The partial trace of a product operator is the product of the one-site traces. -/
theorem ptrace_prodDens_eq (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    ptrace Z (prodDens Z ξ) = (∏ x ∈ Z, trace (ξ x)) • (1 : Op V q) := by
  rcases isEmpty_or_nonempty (Word V q) with hV | ⟨⟨i⟩⟩
  · exact Subsingleton.elim _ _
  have h1 : SupportedOn ∅ (expect Z (prodDens Z ξ)) := by
    simpa using (supportedOn_prodDens Z ξ).expect Z
  have hZ := pow_card_ne_zero Z i
  have hZc := pow_card_ne_zero Zᶜ i
  rw [ptrace_apply, h1.eq_smul_one, trace_expect, trace_prodDens, smul_smul, ← card_add_card_compl Z,
    pow_add]
  congr 1
  field_simp

/-- The one-site power series at `x` with the matrix coefficients `c n`. -/
def siteS (x : V) (c : ℕ → Matrix (Fin q) (Fin q) ℂ) : (Op V q)⟦X⟧ :=
  mk fun n => prodDens {x} fun _ => c n

theorem sSupp_siteS (x : V) (c : ℕ → Matrix (Fin q) (Fin q) ℂ) : SSupp {x} (siteS x c) := fun n => by
  rw [siteS, coeff_mk]
  exact supportedOn_prodDens _ _

/-- `Tr_x ξ_x = 1` identically in `t` if the traces of the coefficients are `1, 0, 0, …`. -/
theorem pt_siteS {x : V} {c : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hc : ∀ n, trace (c n) = if n = 0 then 1 else 0) : pt {x} (siteS x c) = 1 :=
  PowerSeries.ext fun n => by
    rw [coeff_pt, siteS, coeff_mk, ptrace_prodDens_eq, prod_singleton, hc, coeff_one]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]

/-- The product input over a list of sites. -/
def prodS (ξ : V → (Op V q)⟦X⟧) (L : List V) : (Op V q)⟦X⟧ := (L.map ξ).prod

theorem sSupp_prodS {ξ : V → (Op V q)⟦X⟧} {L : List V} {Z : Finset V}
    (h : ∀ x ∈ L, SSupp Z (ξ x)) : SSupp Z (prodS ξ L) := by
  induction L with
  | nil => exact SSupp.one
  | cons x L ih =>
    rw [prodS, List.map_cons, List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Factorization of the product input** at a site of a list without repetitions. -/
theorem prodS_split {ξ : V → (Op V q)⟦X⟧} (hξ : ∀ x, SSupp {x} (ξ x)) {L : List V} (hL : L.Nodup)
    {x : V} (hx : x ∈ L) :
    prodS ξ L = ξ x * prodS ξ (L.erase x) ∧ SSupp {x}ᶜ (prodS ξ (L.erase x)) := by
  refine ⟨?_, sSupp_prodS fun y hy => (hξ y).mono ?_⟩
  · have hp : List.Perm (L.map ξ) ((x :: L.erase x).map ξ) := (List.perm_cons_erase hx).map ξ
    have hc : (L.map ξ).Pairwise Commute := by
      rw [List.pairwise_map]
      exact hL.imp fun {a b} hab => (hξ a).comm (hξ b) (disjoint_singleton.mpr hab)
    rw [prodS, hp.prod_eq' hc, List.map_cons, List.prod_cons, prodS]
  · intro z hz
    rw [mem_singleton.mp hz, mem_compl, mem_singleton]
    rintro rfl
    exact (hL.mem_erase_iff.mp hy).1 rfl

/-! ### The depth from the source -/

/-- The distance from `D`, and `X + 1` if `D` is empty. -/
def depth (dist : V → V → ℕ) (D : Finset V) (X : ℕ) (y : V) : ℝ :=
  if h : D.Nonempty then ((D.inf' h fun d => dist d y : ℕ) : ℝ) else (X : ℝ) + 1

theorem depth_le_of_mem_near {dist : V → V → ℕ} {D : Finset V} {X : ℕ} {r : ℝ} {y : V}
    (hy : y ∈ near dist D r) : depth dist D X y ≤ r := by
  obtain ⟨d, hd, h⟩ := mem_near.mp hy
  rw [depth, dif_pos ⟨d, hd⟩]
  exact le_trans (by exact_mod_cast Finset.inf'_le _ hd) h

theorem depth_le_add {dist : V → V → ℕ} (tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (D : Finset V) (X : ℕ) {x y : V} {ρ : ℝ} (hρ : 0 ≤ ρ) (hxy : (dist x y : ℝ) ≤ ρ) :
    depth dist D X y ≤ depth dist D X x + ρ := by
  by_cases hD : D.Nonempty
  · rw [depth, depth, dif_pos hD, dif_pos hD]
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_inf' hD fun d => dist d x
    rw [he]
    have h1 : D.inf' hD (fun d => dist d y) ≤ dist d y := Finset.inf'_le _ hd
    have h2 := tri d x y
    have h3 : ((D.inf' hD fun d => dist d y : ℕ) : ℝ) ≤ dist d x + dist x y := by
      exact_mod_cast h1.trans h2
    linarith
  · rw [depth, depth, dif_neg hD, dif_neg hD]
    linarith

theorem mem_near_of_depth_le {dist : V → V → ℕ} {D : Finset V} {X : ℕ} {r : ℝ} {y : V}
    (h : depth dist D X y ≤ r) (hr : r < X + 1) : y ∈ near dist D r := by
  by_cases hD : D.Nonempty
  · rw [depth, dif_pos hD] at h
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_inf' hD fun d => dist d y
    rw [he] at h
    exact mem_near.mpr ⟨d, hd, h⟩
  · rw [depth, dif_neg hD] at h
    linarith

theorem near_singleton_subset_ball {dist : V → V → ℕ} (tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (D : Finset V) (X : ℕ) (x : V) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    near dist {x} ρ ⊆ ball (depth dist D X) (depth dist D X x + ρ) := fun y hy => by
  obtain ⟨x', hx', h⟩ := mem_near.mp hy
  rw [mem_singleton.mp hx'] at h
  exact mem_ball.mpr (depth_le_add tri D X hρ h)

theorem ball_subset_of_near {dist : V → V → ℕ} {D I : Finset V} {X : ℕ} (hI : near dist D X ⊆ I)
    {r : ℝ} (hr : r ≤ X) : ball (depth dist D X) r ⊆ I := fun y hy =>
  hI (mem_near_of_depth_le ((mem_ball.mp hy).trans hr) (by linarith))

/-- Cyclicity of the partial trace for series on the traced region. -/
theorem pt_mul_comm {Z : Finset V} {A : (Op V q)⟦X⟧} (hA : SSupp Z A) (B : (Op V q)⟦X⟧) :
    pt Z (A * B) = pt Z (B * A) := PowerSeries.ext fun n => by
  rw [coeff_pt, coeff_pt, coeff_mul, coeff_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => ptrace Z (coeff p.1 B * coeff p.2 A))]
  exact sum_congr rfl fun p _ => ptrace_mul_comm (hA p.1) _

variable [NeZero q]

theorem conjTranspose_ptrace (Z : Finset V) (A : Op V q) : (ptrace Z A)ᴴ = ptrace Z Aᴴ := by
  rw [ptrace_apply, ptrace_apply, conjTranspose_smul, expect_conjTranspose]
  congr 1
  simp

theorem adj_pt (Z : Finset V) (φ : (Op V q)⟦X⟧) : Graded.adj (pt Z φ) = pt Z (Graded.adj φ) :=
  PowerSeries.ext fun n => by
    rw [Graded.coeff_adj, coeff_pt, coeff_pt, Graded.coeff_adj, conjTranspose_ptrace]

theorem adj_siteS (x : V) {c : ℕ → Matrix (Fin q) (Fin q) ℂ} (hc : ∀ n, (c n).IsHermitian) :
    Graded.adj (siteS x c) = siteS x c := PowerSeries.ext fun n => by
  rw [Graded.coeff_adj, siteS, coeff_mk, prodDens_conjTranspose]
  exact prodDens_congr fun y _ => (hc n).eq

/-- The product input is self-adjoint if its one-site factors are. -/
theorem adj_prodS {ξ : V → (Op V q)⟦X⟧} (hξ : ∀ x, SSupp {x} (ξ x))
    (hadj : ∀ x, Graded.adj (ξ x) = ξ x) {L : List V} (hL : L.Nodup) :
    Graded.adj (prodS ξ L) = prodS ξ L := by
  have h1 : ∀ L : List V, Graded.adj (prodS ξ L) = prodS ξ L.reverse := by
    intro L
    induction L with
    | nil => exact adj_one
    | cons x L ih =>
      rw [prodS, List.map_cons, List.prod_cons, Graded.adj_mul, ← prodS, ih, hadj, List.reverse_cons,
        prodS, prodS, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  rw [h1, prodS, prodS]
  have hp : List.Perm (L.reverse.map ξ) (L.map ξ) := (List.reverse_perm L).map ξ
  have hc : (L.reverse.map ξ).Pairwise Commute := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hL.imp fun {a b} hab => ((hξ a).comm (hξ b) (disjoint_singleton.mpr hab)).symm
  exact hp.prod_eq' hc

end Inputs

/-! ### Part (a) for the graded gates, as an identity of power series -/

section Identity
open PowerSeries
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {E : Type*}

/-- **Part (a) of the graded transport, for power series.** The corrected density
`Ω = Re((1 + B) Ξ)`, with `B` the kept part of the levels of the transport of `A₀ = F⁻¹ F₋ - 1`, is a
Hermitian series on `I`, and `Tr_I(Ω F)` and `Tr_I(Ξ F₋)` agree below the degree `n₀`. The levels
clear the sets `Q j = {x ∈ I | depth x < r j}`; the hypothesis `hbig` keeps the supports in `I`. -/
theorem graded_identity {dist : V → V → ℕ} {C c : ℝ} (hC : 0 ≤ C) {X : ℕ} {gate : E → Gate V q}
    {len : E → ℕ} {l : List E} (H : WeakList dist C c X gate len l)
    (tri : ∀ x y z, dist x z ≤ dist x y + dist y z) {dg : E → ℕ} (hdg : ∀ e ∈ l, 1 ≤ dg e)
    {w : ℕ → ℕ} (hw : ∀ d, 1 ≤ w d) (hwm : Monotone w) (hlen : ∀ e ∈ l, ∀ d, dg e ≤ d → len e ≤ w d)
    {mark : E → Prop} [DecidablePred mark] {D I : Finset V}
    (hmark : ∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) (hI : near dist D X ⊆ I)
    {oc : V → ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hoc : ∀ x ∈ I, ∀ n, trace (oc x n) = if n = 0 then 1 else 0) (hherm : ∀ x n, (oc x n).IsHermitian)
    (θ : ℕ → ℕ) (hθ0 : θ 0 = 0) {r : ℕ → ℝ} (hr : Monotone r) {n₀ N : ℕ} (hn₀ : 0 < n₀)
    (hN : n₀ ≤ θ N + 1)
    (hbig : ∀ n < n₀, C * w n + 2 * C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (w n) ≤ X ∧
      r N + 2 * C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (w n) ≤ X) :
    ∃ Ω : (Op V q)⟦X⟧, SSupp I Ω ∧ (∀ n, (coeff n Ω).IsHermitian) ∧
      EqBelow n₀ (pt I (Ω * gramS gate dg l))
        (pt I (prodS (fun x => siteS x (oc x)) I.toList *
          gramS gate dg (l.filter fun e => decide (¬ mark e)))) := by
  classical
  set s8 : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hs8
  have hs80 : 0 ≤ s8 := Real.rpow_nonneg (Nat.cast_nonneg X) _
  set ξ : V → (Op V q)⟦X⟧ := fun x => siteS x (oc x) with hξdef
  set Ξ := prodS ξ I.toList with hΞ
  set F := gramS gate dg l with hF
  set Fi := gramInvS gate dg l with hFi
  set Fx : V → (Op V q)⟦X⟧ := fun x => gramS gate dg (l.filter fun e => decide (x ∉ (gate e).supp))
    with hFx
  set Fm := gramS gate dg (l.filter fun e => decide (¬ mark e)) with hFm
  set dep := depth dist D X with hdep
  set R : ℕ → ℝ := fun d => 2 * C * max s8 (w d) with hR
  set b₀ : ℕ → ℝ := fun d => C * w d + R d with hb₀
  have hdgf : ∀ (p : E → Bool), ∀ e ∈ l.filter p, 1 ≤ dg e := fun p e he =>
    hdg e (List.mem_of_mem_filter he)
  -- the data of the transport
  have HD : SiteData I F Fi Ξ Fx ξ :=
    { inv := gramS_mul_gramInvS hdg
      miss := fun x _ => sSupp_gramS_miss x l
      const := fun x _ => by
        rw [map_sub, coeff_one, if_pos rfl, coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
          coeff_zero_gramInvS hdg, coeff_zero_gramS (hdgf _), Matrix.one_mul, sub_self]
      tr := fun x hx => pt_siteS (hoc x hx)
      supp := fun x _ => sSupp_siteS x (oc x)
      split := fun x hx => by
        obtain ⟨h1, h2⟩ := prodS_split (fun y => sSupp_siteS y (oc y)) I.nodup_toList
          (mem_toList.mpr hx)
        exact ⟨_, h1, h2⟩ }
  have hR0 : ∀ d, 0 ≤ R d := fun d => by
    simp only [hR]
    have : 0 ≤ max s8 (w d : ℝ) := le_max_of_le_left hs80
    positivity
  have hRm : Monotone R := fun d d' h => by
    simp only [hR]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by exact_mod_cast hwm h)) (by positivity)
  -- the reach of the steps
  have hreach : Reach dep I Fi Fx R := fun x _ d => by
    have h1 := WeakList.supportedOn_coeff_ratio H tri hdg hw hlen
      (keep := fun e => decide (x ∉ (gate e).supp)) d (Z := {x}) fun e _ hk => by
        refine .inl (Finset.not_disjoint_iff.mpr ⟨x, ?_, mem_singleton_self x⟩)
        simpa using hk
    have h2 := (h1.neg).mono (near_singleton_subset_ball tri D X x (hR0 d))
    rwa [← map_neg, neg_sub] at h2
  -- the start `A₀ = F⁻¹ F₋ - 1`
  have hA₀ : DepBound dep (Fi * Fm - 1) b₀ := fun d => by
    have h1 := WeakList.supportedOn_coeff_ratio H tri hdg hw hlen
      (keep := fun e => decide (¬ mark e)) d (Z := near dist D (C * w d)) fun e he hk => by
        refine .inr ((hmark e (List.mem_of_mem_filter he) (by simpa using hk)).trans
          (near_mono (subset_refl D) ?_))
        have := hlen e (List.mem_of_mem_filter he) d (by
          have := (List.mem_filter.mp he).2
          simp only [decide_eq_true_eq] at this
          omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hC
    refine h1.mono fun y hy => mem_ball.mpr ?_
    exact depth_le_of_mem_near ((near_near tri D _ _) hy)
  have hb₀m : Monotone b₀ := fun d d' h => by
    simp only [hb₀]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hwm h) hC) (hRm h)
  -- the levels
  set Q : ℕ → Finset V := fun j => I.filter fun y => dep y < r j with hQ
  set L : ℕ → List V := fun j => (Q j).toList with hL
  have hLI : ∀ j, ∀ x ∈ L j, x ∈ I := fun j x hx => (mem_filter.mp (mem_toList.mp hx)).1
  have hLr : ∀ j, ∀ x ∈ L j, dep x ≤ r j := fun j x hx => (mem_filter.mp (mem_toList.mp hx)).2.le
  set B := kept Fi Fx ξ L θ n₀ (Fi * Fm - 1) N with hB
  have hBs : SSupp I B := fun n => by
    by_cases hn : n < n₀
    · refine (supportedOn_coeff_kept HD hRm hR0 hreach hLI hr hLr θ n₀ hb₀m hA₀ N n).mono
        (ball_subset_of_near hI (max_le ?_ ?_))
      · exact (hbig n hn).1
      · exact (hbig n hn).2
    · rw [coeff_kept_eq_zero θ (by omega) L _ N (not_lt.mp hn)]
      exact supportedOn_zero _
  have hΞs : SSupp I Ξ := sSupp_prodS fun x hx => (sSupp_siteS x (oc x)).mono
    (singleton_subset_iff.mpr (mem_toList.mp hx))
  set Ω' := (1 + B) * Ξ with hΩ'
  have hΩ's : SSupp I Ω' := (SSupp.one.add hBs).mul hΞs
  have hid := transport_identity HD hLI θ n₀ Fm hN
  rw [← hB, mul_assoc] at hid
  -- the Hermitian part
  refine ⟨(1 / 2 : ℂ) • (Ω' + Graded.adj Ω'), fun n => ?_, fun n => ?_, ?_⟩
  · rw [coeff_smul, map_add, Graded.coeff_adj]
    exact ((hΩ's n).add (hΩ's n).conjTranspose).smul _
  · rw [coeff_smul, map_add, Graded.coeff_adj]
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  · have hΞa : Graded.adj Ξ = Ξ := adj_prodS (fun x => sSupp_siteS x (oc x))
      (fun x => adj_siteS x (hherm x)) I.nodup_toList
    have e1 : pt I (Ξ * Fm) = pt I (Fm * Ξ) := pt_mul_comm hΞs Fm
    have e2 : pt I (Ω' * F) = pt I (F * Ω') := pt_mul_comm hΩ's F
    have e3 : pt I (Graded.adj Ω' * F) = Graded.adj (pt I (F * Ω')) := by
      rw [adj_pt, show Graded.adj (F * Ω') = Graded.adj Ω' * F by
        rw [Graded.adj_mul, hF, adj_gramS]]
    have e4 : Graded.adj (pt I (Fm * Ξ)) = pt I (Fm * Ξ) := by
      rw [adj_pt, show Graded.adj (Fm * Ξ) = Ξ * Fm by
        rw [Graded.adj_mul, hΞa, hFm, adj_gramS]]
      exact pt_mul_comm hΞs Fm
    have h2 : EqBelow n₀ (pt I (Graded.adj Ω' * F)) (pt I (Fm * Ξ)) := by
      rw [e3, ← e4]
      exact hid.symm.adj
    intro n hn
    rw [smul_mul_assoc, add_mul, show pt I ((1 / 2 : ℂ) • (Ω' * F + Graded.adj Ω' * F)) =
      (1 / 2 : ℂ) • (pt I (Ω' * F) + pt I (Graded.adj Ω' * F)) from PowerSeries.ext fun k => by
        rw [coeff_pt, coeff_smul, coeff_smul, map_add, map_add, map_smul, map_add, coeff_pt, coeff_pt],
      coeff_smul, map_add, e2, (hid.symm n hn), h2 n hn, e1, ← two_smul ℂ, smul_smul]
    norm_num

end Identity

end GradedTransport
end GibbsDepth
