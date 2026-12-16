import Gibbs.Circuit.Extraction

/-! # Exact transmission with clean children and stability with up to four bad children -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

@[simp] lemma spotless (w : Style) : spoiled w ∅ = ∅ := by
  simp [spoiled,mark,disturbed]

lemma Seen.clean (h : Seen w g R ∅ f) (e : g.live p) (m : R p) :
    Encodes (output w f p) (label w g f p) := by
  have k := h.extract
  rw [spotless] at k
  intro i
  rw [label,k.row (i := i) (by simp) (by simp),signal,if_pos e]
  exact sum_congr rfl fun j _ => h.data e m (by simp) j

def Correct (w : Style) (g : Gate) (D : Finset Pt) (f : Canvas) :=
  ∀ c, Rect 0 N c → c ∉ D → (device w g c).ok (ports f c)

def majority (w : Style) (f : Canvas) : Ports :=
  fun p => vote (fun i => ∑ j, output w f p (i,j))

theorem Correct.majority_ok (h : Correct w g D f) (e : D.card ≤ 4) :
    g.ok (majority w f) :=
  ((all_seen h).label_ok e).change fun _ l => ((all_seen h).decode e l trivial).symm

theorem Correct.exact (h : Correct w g ∅ f) : words g (output w f) (majority w f) := by
  refine ⟨h.majority_ok (by simp),fun p v => ?_⟩
  have u := (all_seen h).clean v trivial
  simpa only [majority,u.vote] using u

theorem realize {s : Supply} {m : Ports} (b : words g s m) (w : Style) :
    ∃ f, Correct w g ∅ f ∧ output w f = s := by
  obtain ⟨f,a⟩ := fill (z := (0,0)) (D := ∅) g w s (fun _ => False)
    (Or.inl ⟨m,b⟩) (by simp) (by simp) (by simp [mark])
  exact ⟨f,fun c _ _ => a.ok _ (fun _ _ t => t),funext fun p => funext fun i => a.word p i⟩


end Gibbs.Circuit
