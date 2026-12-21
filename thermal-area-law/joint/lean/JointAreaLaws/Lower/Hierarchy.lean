import JointAreaLaws.Lower.Dyadic

/-! Existence of the comparison operator with simultaneous energy cost
and heat smoothing bounds. -/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset
open scoped Matrix.Norms.L2Operator

variable {N m a : ℕ} {C : Type} [Fintype C] [DecidableEq C]

theorem segment_split (a m N : ℕ) :
    Disjoint (segment (N := N) a m) (segment (a+m) m) ∧
    segment (N := N) a m ∪ segment (a+m) m = segment a (2*m) := by
  constructor
  · apply disjoint_left.mpr; intro x hx hy; rw [mem_segment] at hx hy;omega
  ext i; simp only [mem_union,mem_segment];omega

theorem path_split (v : Register N C → ℂ) (a m : ℕ) :
    form (pathEnergy N C a (2*m)) v =
    form (pathEnergy N C a m) v + form (pathEnergy N C (a+m) m) v := by
  rw [← form_add,pathEnergy,pathEnergy,pathEnergy,sum_Ico_consecutive _ (by omega) (by omega),
    show a+2*m=a+m+m by omega]

theorem node_cost (v : Register N C → ℂ) (t : ℝ) (ht : 0 < t) (h : a+m ≤ N) (hm : 0 < m) :
    form (node C (segment a m) t) v ≤
    4*t*m^2*form (pathEnergy N C a m) v := by
  rw [node,form_scale,segment_card h]
  apply (mul_le_mul_of_nonneg_left (complete_compare v h) (by positivity : 0 ≤ t/m)).trans_eq
  field_simp

theorem hierarchy [Nonempty C] (h : ℕ) (a : ℕ) (ha : a+2^h ≤ N) (t : ℝ) (ht : 0 < t) :
    ∃ X : Op (Register N C), X.IsHermitian ∧ Generated (segment a (2^h)) X ∧
      Smooth (segment a (2^h)) t X ∧
      ∀ v, form X v ≤ 8*t*((2^h:ℕ):ℝ)^2*form (pathEnergy N C a (2^h)) v := by
  induction h generalizing t a with
  | zero =>
    rw [pow_zero] at ha ⊢
    let i : Fin N := ⟨a,by omega⟩
    have e : segment (N := N) a 1 = {i} := by
      ext j; rw [mem_segment,mem_singleton,Fin.ext_iff]; unfold i; simp;omega
    rw [e]
    refine ⟨0, isHermitian_zero, fun _ _ => Commute.zero_right _,?_,?_⟩
    · intro v x
      simp only [neg_zero,NormedSpace.exp_zero,one_mulVec,card_singleton, Nat.factorial_one,
        Nat.cast_one,mul_one,div_one,orbit,perms_singleton,sum_singleton]
      change ‖v x‖ ≤ exp (15/t)*‖v x‖
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))
    · intro v; rw [form_zero]; exact mul_nonneg (by positivity) (path_nonneg _ _ _)
  | succ h ih =>
    rw [pow_succ'] at ha ⊢
    let m := 2^h
    have hm : 0 < m := by unfold m; positivity
    have hA : a+m ≤ N := by omega
    have hB : a+m+m ≤ N := by omega
    obtain ⟨X,hx,gx,sx,cx⟩ := ih a hA (2*t) (by positivity)
    obtain ⟨Y,hy,gy,sy,cy⟩ := ih (a+m) hB (2*t) (by positivity)
    obtain ⟨hd,he⟩ := segment_split a m N
    refine ⟨node C (segment a (2*m)) t+(X+Y),?_,gx.combine gy he _,
      smooth_parent hm (segment_card hA) (segment_card hB) hd he ht gx gy sx sy,?_⟩
    · exact (show (node C (segment (N := N) a (2*m)) t).IsHermitian from
        node_star _ _).add (hx.add hy)
    intro v
    have hc := node_cost v t ht ha (by positivity)
    rw [form_add,form_add]
    refine (add_le_add hc (add_le_add (cx v) (cy v))).trans_eq ?_
    change 4*t*((2*m:ℕ):ℝ)^2*form (pathEnergy N C a (2*m)) v +
      (8*(2*t)*(m:ℝ)^2*form (pathEnergy N C a m) v +
       8*(2*t)*(m:ℝ)^2*form (pathEnergy N C (a+m) m) v) =
       8*t*((2*m:ℕ):ℝ)^2*form (pathEnergy N C a (2*m)) v
    rw [path_split]
    push_cast; ring

end JointAreaLaws.Lower
