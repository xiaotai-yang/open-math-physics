import JointAreaLaws.Lower.Code

/-! Each point is in at most 33 windows counted with multiplicity.
The three possible centers have two slots, five commands per slot
and a single diagonal test. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset

abbrev TermId (m n : ℕ) := Site m n ⊕ (Fin n × Cmd m)

def Cmd.tag {m : ℕ} : Cmd m → Fin 5
  | .flip _ => 0
  | .hop _ => 1
  | .step _ => 2
  | .link => 3
  | .exit => 4

variable {m n : ℕ} [NeZero m]

theorem Cmd.tag_inj {g h : Cmd m} (he : g.whereAt = h.whereAt) (ht : g.tag = h.tag) : g = h := by
  cases g <;> cases h <;> simp_all [whereAt,tag]

def termSite : TermId m n → Site m n
  | .inl z => z
  | .inr (e,g) => g.center e

def kind : TermId m n → Option (Bool × Fin 5)
  | .inl _ => none
  | .inr (_,g) => some (decide (g.whereAt.val < m),g.tag)

theorem kind_inj {u v : TermId m n} (h : termSite u = termSite v) (hk : kind u = kind v) : u = v := by
  rcases u with u | ⟨a,g⟩ <;> rcases v with v | ⟨b,l⟩ <;> try contradiction
  · exact congrArg Sum.inl h
  have hp : place a g.whereAt = place b l.whereAt := h
  have he := (Prod.mk.inj (Option.some.inj hk))
  have ha : a = b := by
    have hz := congrArg (fun u => u.1.val) hp
    unfold place at hz
    have hb := he.1
    split_ifs at hz with h₁ h₂ h₂ <;> simp [h₁,h₂] at hb hz <;> omega
  subst b
  exact congrArg Sum.inr (Prod.ext rfl (Cmd.tag_inj (place_inj _ hp) he.2))

def region (i : TermId m n) := window (termSite i)

theorem incidence (p : (chain m n).Point) :
    (univ.filter fun i : TermId m n => p ∈ region i).card ≤ 33 := by
  let U := univ.filter fun i : TermId m n => p ∈ region i
  have h (i : ↥U) : (p 0).val ≤ serial (termSite i.val)+1 ∧
      serial (termSite i.val) ≤ (p 0).val + 1 := by
    have hh := (window_mem _ p).mp (mem_filter.mp i.property).2
    unfold Nat.dist at hh
    omega
  let f (i : ↥U) : Fin 3 × Option (Bool × Fin 5) :=
    (⟨serial (termSite i.val)+1 - (p 0).val,by have := h i;omega⟩,kind i.val)
  have hf : Function.Injective f := by
    intro i j he
    have ht : serial (termSite i.val)+1 - (p 0).val = serial (termSite j.val)+1 - (p 0).val :=
      congrArg (fun u => u.1.val) he
    have := h i
    have := h j
    exact Subtype.ext (kind_inj (serial_inj (by omega)) (congrArg Prod.snd he))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hc
  simpa [Fintype.card_prod] using hc

end JointAreaLaws.Lower.Tape
