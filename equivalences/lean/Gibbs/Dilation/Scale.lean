import Gibbs.Dilation.Localize
import Mathlib.Tactic.Ring

/-! # Repair on the raw lattice at a given scale -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
open Gibbs.Seams
open Gibbs.Placement
namespace Gibbs.Dilation
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}
variable {H : Clip}
variable {l h r₀ t₀ : ℤ} {i₁ i₂ : Index}
variable {J : Pane}

structure Fixed (G : Pt → Gate) (P : Pane) (f : Canvas) (z : Pt)
    (r R : ℤ) (u : Canvas) : Prop where
  hide : ∀ c, NearBy z r c → ports u c = 0
  solve : ∀ c, P.retains c → NearBy z R c → Passes G u c
  keep : ∀ c, ¬NearBy z R c → ports u c = ports f c

theorem at_scale (m : 0 < i) (a : 0 ≤ r) (b : 2*r < length n)
    (l : Wide P (length (n+1))) (v : 10*length (n+1) ≤ r₀)
    (h : Annulus (board (n+1+i) w g) P f z r r₀) :
    ∃ u, Fixed (board (n+1+i) w g) P f z r r₀ u := by
  have s := local_data m a b l (w := w) (g := g) (f := f) (z := z)
    (fun _ t d o => h _ t (d.more v) o)
  let C := block N (block (length n) (corner z r))
  obtain ⟨u,k⟩ := s.repair
  refine ⟨u,fun _ => concealed k b,fun c j y => ?_,fun c e => ?_⟩
  · by_cases d : NearBy C 8 (block (length (n+1)) c)
    · exact solved k m j d
    rw [Passes,unchanged k d]
    exact h _ j y (fun t => d (marked_near b t))
  apply unchanged k
  intro t
  have u : r ≤ length (n+1) := by
    have := mul_le_mul_of_nonneg_left wide.le (len_pos n).le
    rw [next];omega
  have i := nearby a u t (spot_in (len_pos _) c)
  rw [tile_div] at i
  exact e (i.more v)

lemma growth (n : ℕ) : (n:ℤ) < length n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_le_mul_of_nonneg_left (show 2 ≤ N by have := wide;omega) (len_pos n).le
    rw [next];omega

lemma suitable (h : 0 < r) :
    ∃ n, 2*r < length n ∧ length (n+1) ≤ (N*N*2)*r := by
  have e : ∃ n, 2*r < length n := ⟨(2*r).toNat,lt_of_le_of_lt (by omega) (growth _)⟩
  have p := Nat.find_spec e
  have l : Nat.find e ≠ 0 := by
    intro k;rw [k,len_zero] at p;omega
  obtain ⟨n,j⟩ := Nat.exists_eq_succ_of_ne_zero l
  rw [j] at p
  have m : length n ≤ 2*r := by
    by_contra! u
    have := Nat.find_min' e u
    omega
  refine ⟨n+1,p,?_⟩
  rw [next,next]
  calc
    _ = N*N*length n := by ring
    _ ≤ N*N*(2*r) := mul_le_mul_of_nonneg_left m (mul_nonneg large.le large.le)
    _ = _ := by ring

end Gibbs.Dilation
