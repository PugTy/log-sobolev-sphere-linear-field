import TiltedSphere.Analysis.Conditional
import TiltedSphere.Analysis.Influence
import TiltedSphere.Main.TheoremOne

/-! Apply contraction to the normalized iteration. Pass to the limiting coefficient in the entropy inequality. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma spin_start {L} (l : LipschitzWith L f) (p : ∀ x, 0 < f x) :
    ∃ v : siteVector N, (∀ i, 0 ≤ v i) ∧ coordLip (Real.log ∘ f) v := by
  letI : Nonempty (configuration d N) := ⟨fun _ => pole d⟩
  obtain ⟨height,_,m⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=configuration d N)) l.continuous.continuousOn
  have b (x y : configuration d N) : Real.log (f x)-Real.log (f y) ≤ (L:ℝ)/f height*dist x y := by
    rw [← Real.log_div (p x).ne' (p y).ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (p x) (p y))).trans
    rw [show f x/f y-1 = (f x-f y)/f y by rw [sub_div,div_self (p y).ne'],div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (p height) (m (mem_univ y))
    simpa [Real.dist_eq] using (le_abs_self (f x-f y)).trans
      (by simpa [Real.dist_eq] using l.dist_le_mul x y)
  have a := div_nonneg L.coe_nonneg (p height).le
  refine ⟨WithLp.toLp 2 (fun _ => (L:ℝ)/f height),fun _ => a,?_⟩
  intro i x y
  have e : dist (update x i y) x ≤ dist y (x i) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    by_cases h : j = i
    · subst j; simp
    simp [h,dist_nonneg]
  refine le_trans (b:= (L:ℝ)/f height*dist (update x i y) x) ?_ (mul_le_mul_of_nonneg_left e a)
  exact abs_sub_le_iff.mpr ⟨b _ _,by rw [dist_comm]; exact b _ _⟩

lemma factor_at {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {D : ℝ} (pos : 0 < D) (ctl : log_control h D)
    {B : couplingMatrix N} (b : influences h B) (u : Continuous U) : factor U (op B/D*(d+1)) := by
  intro f p l
  obtain ⟨L,l⟩ := l
  obtain ⟨v,t,e⟩ := spin_start l p
  have q : good f := ⟨l.continuous,p⟩
  letI := gibbs_prob u
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases n : N = 0
  · subst N
    have j := ent_upper (μ:=gibbs U) q e
    simp at j
    rw [le_antisymm j (entropy_nn q)]
    simp
  have m : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n
  have height : 0 ≤ thresholdAt D B := add_nonneg (sub_nonneg.mpr m)
    (div_nonneg (op_bound B).1 (by positivity))
  have k (α : ℝ) (r : thresholdAt D B < α) : phi U α f ≤ 0 := by
    have A := height.trans_lt r
    refine iterate_phi u A (div_nonneg height A.le) ((div_lt_one A).mpr r) ?_ q t e
    intro g F w P unitSphere T isWeakGradient
    refine ⟨_,?_,score_lip_at a pos ctl b P T isWeakGradient A unitSphere,rate_at pos B w A m⟩
    intro j
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr m) (T j))
      (div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (T i) (b.2.1 i j))
        (by positivity))) A.le
  have c : Continuous (fun r => phi U r f) := by unfold phi; fun_prop
  have j : phi U (thresholdAt D B) f ≤ 0 :=
    le_of_tendsto (c.continuousWithinAt (s:=Ioi (thresholdAt D B)) (x:=thresholdAt D B))
      (Filter.eventually_of_mem self_mem_nhdsWithin k)
  unfold phi thresholdAt at j
  rw [mul_div_cancel_right₀ _ (by positivity : (d:ℝ)+1 ≠ 0)]
  linarith

lemma factor_of_bounds (hd : 0 < d) {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {B : couplingMatrix N} (b : influences h B) (u : Continuous U) : factor U (op B) := by
  have v := factor_at a (by positivity : 0 < (d:ℝ)+1) (uniform_control hd h) b u
  rwa [div_mul_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)] at v

theorem factorization (hd : 0 < d) {b : ℝ} (U : configuration d N → ℝ)
    (s : system U b) : factor U b := by
  obtain ⟨h,a,rfl⟩ := s
  exact factor_of_bounds hd (h:=h) a (field_influence a) (field_continuous a)
end Spin
end

end TiltedSphere
