import Magnets.Spur.Embed

/-! # Exact one-site decoding, including the idle case -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

open Tiny.Spur
variable {e₃ : Embed Λ Three}

lemma at_point {h : Λ} (s : h ∈ ({i,j,k₀} : Finset Λ)) : ∃ l, h = points i j k₀ l := by
  simp only [mem_insert,mem_singleton] at s
  rcases s with rfl|rfl|rfl
  · exact ⟨none,rfl⟩
  · exact ⟨some false,rfl⟩
  exact ⟨some true,rfl⟩

lemma Trio.decoder (p : Trio i j k₀ e₃) (m : Bool) :
    ∃ v : Gate (Bits Λ), ∃ D P, Decoder i {i,j,k₀} (rod i j k₀ m) v D P := by
  let v : Gate (Bits Λ) := ⟨e₃ (rot m),embed_unitary e₃ (rot_unitary m)⟩
  let V := e₃.comp aux
  have t : Gap (V delta) (V vac) 1 := flag_gap.embed V
  have e (Y) : turn v (e₃ Y) = e₃ (rot m * Y * (rot m)ᴴ) := by
    rw [turn_eq,map_mul,map_mul,embed_star]
  refine ⟨v,V delta,V vac,p.reg.localize _,p.reg.real (rot_real _),?_,p.fresh _,p.reg.localize _,
    t,ground_from t.proj (embed_ne V vac_ne) ?_,?_⟩
  · rw [←p.rod_eq,e,intertwine];rfl
  · rw [←map_mul,no_energy,map_zero]
  intro h s
  obtain ⟨l,rfl⟩ := at_point s
  refine ⟨gain m l,(normalization m l).2,fun a => ?_⟩
  have o := congrArg e₃ (extract m l a)
  rw [map_mul,map_mul,map_smul,←e,p.tip,map_mul,map_mul,p.tip] at o
  exact o

lemma Sprout.install (p : Sprout i S L₀) :
    ∃ v : Gate (Bits Λ), ∃ D P, Decoder i S L₀ v D P := by
  rcases p with ⟨rfl,rfl⟩|⟨j,k,m,h,u,w,rfl,rfl⟩
  · exact ⟨1,0,1,Decoder.one _⟩
  obtain ⟨e,q⟩ := make_trio h u w
  exact q.decoder m

lemma Sprout.localize (p : Sprout i S L₀) : Supported (names S) L₀ := by
  rcases p with ⟨rfl,rfl⟩|⟨j,k,m,h,u,w,rfl,rfl⟩
  · exact local_zero _
  apply rod_local <;> simp [names]

end Chiral
end Magnets
