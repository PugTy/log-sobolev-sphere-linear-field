import TiltedSphere.Analysis.MaximumPrinciple

/-! Compare two positive solutions using the divided difference of t log t. Apply the comparison on a quarter sphere to rule out a vanishing folded moment. -/

noncomputable section
namespace TiltedSphere

section
open Set MeasureTheory

noncomputable def logSecantSlope (a b : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 + Real.log (t * a + (1 - t) * b))

lemma seg_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < t * a + (1 - t) * b := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; linarith
  · have := mul_pos h ha
    have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hb.le
    linarith

lemma log_secant_integrand_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ => 1 + Real.log (t * a + (1 - t) * b)) (Icc 0 1) :=
  continuousOn_const.add
    (ContinuousOn.log (by fun_prop) fun _ ht => (seg_pos ha hb ht).ne')

theorem mul_log_secant_slope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log a - b * Real.log b = logSecantSlope a b * (a - b) := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => (t * a + (1 - t) * b) * Real.log (t * a + (1 - t) * b))
      ((1 + Real.log (t * a + (1 - t) * b)) * (a - b)) t := by
    intro t ht
    rw [hI] at ht
    have h1 : HasDerivAt (fun t : ℝ => t * a + (1 - t) * b) (a - b) t := by
      have := ((hasDerivAt_id t).mul_const a).add
        (((hasDerivAt_id t).const_sub 1).mul_const b)
      exact this.congr_deriv (by ring)
    have hne := (seg_pos ha hb ht).ne'
    refine (h1.mul (h1.log hne)).congr_deriv ?_
    linear_combination mul_div_cancel₀ (a - b) hne
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 + Real.log (t * a + (1 - t) * b)) * (a - b)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact (log_secant_integrand_continuous ha hb).mul continuousOn_const)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_mul_const] at this
  rw [logSecantSlope, this]
  norm_num

theorem log_secant_slope_lt_left {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < a') : logSecantSlope a b < logSecantSlope a' b := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    (log_secant_integrand_continuous ha hb) (log_secant_integrand_continuous (ha.trans h) hb) (fun t ht => ?_) ⟨1, by simp, ?_⟩
  · have := Real.log_le_log (seg_pos ha hb (Ioc_subset_Icc_self ht))
      (show t * a + (1 - t) * b ≤ t * a' + (1 - t) * b by nlinarith [ht.1])
    linarith
  · simpa using Real.log_lt_log ha h

theorem log_secant_slope_lt_right {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b < b') : logSecantSlope a b < logSecantSlope a b' := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    (log_secant_integrand_continuous ha hb) (log_secant_integrand_continuous ha (hb.trans h)) (fun t ht => ?_) ⟨0, by simp, ?_⟩
  · have := Real.log_le_log (seg_pos ha hb (Ioc_subset_Icc_self ht))
      (show t * a + (1 - t) * b ≤ t * a + (1 - t) * b' by nlinarith [ht.2])
    linarith
  · simpa using Real.log_lt_log hb h

variable {X : Type*} {S : Submodule ℝ (X → ℝ)} {Lm : S →ₗ[ℝ] (X → ℝ)} {d : ℝ} {V : X → ℝ}

theorem rhs_four_pos {a b c e : ℝ} (hd : 0 < d) (he : 0 < e) (hab : b < a)
    (hce : e < c) (hbe : e < b) : 0 < d * (logSecantSlope a c - logSecantSlope b e) * (b - e) := by
  have hb : 0 < b := he.trans hbe
  have h1 : logSecantSlope b e < logSecantSlope a e := log_secant_slope_lt_left hb he hab
  have h2 : logSecantSlope a e < logSecantSlope a c := log_secant_slope_lt_right (hb.trans hab) he hce
  have h3 : 0 < logSecantSlope a c - logSecantSlope b e := by linarith
  have h4 : 0 < b - e := by linarith
  positivity

theorem square_gap {a b c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hbe : e < b)
    (hab : b < a) (h : b - e ≤ a - c) : 0 < a ^ 2 - b ^ 2 - c ^ 2 + e ^ 2 := by
  rcases le_total c e with hce | hce
  · nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < a + b),
      mul_nonneg (sub_nonneg.mpr hce) (add_nonneg hc he)]
  · nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < a + b - (c + e)),
      mul_nonneg (by linarith : 0 ≤ (a - b) - (c - e)) (add_nonneg hc he)]
end

section
open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def comparisonPotential (d : ℝ) (P A B : X → ℝ) (x : X) :=
  P x + d * logSecantSlope (A x) (B x)
end

section
open Set

variable {d : ℕ} {V : unitSphere d → ℝ}
def eulerLagrange (V : unitSphere d → ℝ) (g : ambientSpace d → ℝ) : Prop :=
  ∀ x : unitSphere d, -sphereLaplacian g x = d * (g x.val * Real.log (g x.val)) + V x*g x.val

theorem lap_sub {a b : ambientSpace d → ℝ} (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b)
    (x : unitSphere d) : sphereLaplacian (a-b) x = sphereLaplacian a x - sphereLaplacian b x := by
  have h := (trace_affine (-1) (TiltedSphere.reg_ext ca x) (TiltedSphere.reg_ext cb x)).2
  rw [← arc_lap,← arc_lap,← arc_lap]
  simpa only [TiltedSphere.restrictToSphere,Pi.sub_apply,neg_one_mul,sub_eq_add_neg] using h

theorem strict_or_equal {Ω : Set (unitSphere d)} (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cv : Continuous V) {a b : ambientSpace d → ℝ} (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b)
    (ha : eulerLagrange V a) (hb : eulerLagrange V b) (pb : ∀ x : unitSphere d, 0 < b x.val)
    (le : ∀ x ∈ Ω, b x.val ≤ a x.val) :
    (∀ x ∈ Ω, a x.val - b x.val = 0) ∨ ∀ x ∈ Ω, 0 < a x.val - b x.val := by
  have cl : Continuous (fun x : unitSphere d => -((d:ℝ)*Real.log (b x.val)+V x)) :=
    ((continuous_const.mul ((cb.continuous.comp continuous_subtype_val).log
      (fun x => (pb x).ne'))).add cv).neg
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn cl.continuousOn
  apply strong_maximum_principle d Ω (a-b) K op conn (ca.sub cb)
  intro x hx
  have h := le x hx
  have p := pb x
  have H := hK x (mem_univ _)
  rw [Real.norm_eq_abs] at H
  refine ⟨sub_nonneg.mpr h,?_⟩
  rw [lap_sub ca cb,Pi.sub_apply]
  have F := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) H) (sub_nonneg.mpr h)
  have G := mul_le_mul_of_nonneg_left (Real.log_le_log p h)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (p.trans_le h).le)
  linarith only [F,G,ha x,hb x]

theorem one_mirror {Ω : Set (unitSphere d)} (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cv : Continuous V) {a b m : ambientSpace d → ℝ}
    (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b) (cm : ContDiff ℝ 2 m)
    (ha : eulerLagrange V a) (hb : eulerLagrange V b) (hm : eulerLagrange V m)
    (pa : ∀ x : unitSphere d, 0 < a x.val) (pb : ∀ x : unitSphere d, 0 < b x.val)
    (sort : ∀ x ∈ Ω, m x.val = max (a x.val) (b x.val)) :
    (∀ x ∈ Ω, a x.val = b x.val) ∨ (∀ x ∈ Ω, a x.val < b x.val) ∨
    ∀ x ∈ Ω, b x.val < a x.val := by
  rcases strict_or_equal op conn cv cm ca hm ha pa
    (fun x hx => (le_max_left _ _).trans_eq (sort x hx).symm) with h|h
  · rcases strict_or_equal op conn cv cm cb hm hb pb
      (fun x hx => (le_max_right _ _).trans_eq (sort x hx).symm) with g|g
    · left; intro x hx; linarith [h x hx,g x hx]
    · right; right; intro x hx; linarith [h x hx,g x hx]
  right; left; intro x hx
  have t := sub_pos.mp (h x hx)
  rw [sort x hx] at t
  exact (lt_max_iff.mp t).resolve_left (lt_irrefl _)
end

section
open Set

variable {d : ℕ}

lemma continuous_log_secant_slope {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g) (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) :
    Continuous (fun x => logSecantSlope (f x) (g x)) := by
  let r := fun t : ℝ => max 0 (min t 1)
  have cr : Continuous r := by unfold r; fun_prop
  let F := fun (x : X) (t : ℝ) => 1 + Real.log (r t*f x+(1-r t)*g x)
  have h : Continuous (Function.uncurry F) := by
    refine continuous_const.add (Continuous.log (by fun_prop) ?_)
    intro p
    exact (seg_pos (pf p.1) (pg p.1)
      (show r p.2 ∈ Icc (0:ℝ) 1 from ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩)).ne'
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=MeasureTheory.volume) h 0 1).congr ?_
  intro x
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [F,r,min_eq_left ht.2,max_eq_right ht.1]

def classicalSolution (V : unitSphere d → ℝ) (f : ambientSpace d → ℝ) :=
  ContDiff ℝ 2 f ∧ (∀ x : unitSphere d, 0 < f x.val) ∧
  ∀ x : unitSphere d, -sphereLaplacian f x = d*(f x.val * Real.log (f x.val)) + V x*f x.val

theorem compare_differences (hd : 0 < d) (a : unitSphere d) {V : unitSphere d → ℝ} (cv : Continuous V)
    {A B C D : ambientSpace d → ℝ} (ea : classicalSolution V A) (eb : classicalSolution V B)
    (ec : classicalSolution V C) (ed : classicalSolution V D)
    (side : ∀ x ∈ TiltedSphere.closedWedge a height, TiltedSphere.axisHeight a x = 0 →
      A x.val = B x.val ∧ C x.val = D x.val)
    (equator : ∀ x ∈ TiltedSphere.closedWedge a height, height x = 0 → A x.val = C x.val ∧ B x.val = D x.val)
    (ab : ∀ x ∈ TiltedSphere.closedWedge a height, 0 < TiltedSphere.axisHeight a x → B x.val < A x.val)
    (order : ∀ x ∈ TiltedSphere.openWedge a height, D x.val < C x.val ∧ C x.val < A x.val ∧ D x.val < B x.val) :
    ∀ x ∈ TiltedSphere.openWedge a height, C x.val - D x.val ≤ A x.val - B x.val ∧
      0 < A x.val^2 - B x.val^2 - C x.val^2 + D x.val^2 := by
  let U := comparisonPotential d V (TiltedSphere.restrictToSphere A) (TiltedSphere.restrictToSphere B)
  have cu : Continuous U := cv.add (continuous_const.mul
    (continuous_log_secant_slope (ea.1.continuous.comp continuous_subtype_val)
      (eb.1.continuous.comp continuous_subtype_val) ea.2.1 eb.2.1))
  have sol (x : unitSphere d) : -sphereLaplacian (A-B) x = U x * ((A-B) x.val) := by
    rw [lap_sub ea.1 eb.1]
    simp only [U,comparisonPotential,TiltedSphere.restrictToSphere,Pi.sub_apply]
    linear_combination ea.2.2 x - eb.2.2 x + (d:ℝ)*mul_log_secant_slope (ea.2.1 x) (eb.2.1 x)
  have cmp : ∀ x ∈ TiltedSphere.closedWedge a height, 0 ≤ ((A-B)-(C-D)) x.val := by
    refine TiltedSphere.axis_sign (H:=(A-B)-(C-D)) (w:=A-B) a (by unfold height; fun_prop) cu
      ((ea.1.sub eb.1).sub (ec.1.sub ed.1)) (ea.1.sub eb.1) ?_ ?_ ?_ ?_ ?_
    · intro x k nq
      simp only [Pi.sub_apply]
      rcases k.1.eq_or_lt with h|h
      · rw [(side x k h.symm).1,(side x k h.symm).2]; ring
      have e := equator x k (le_antisymm (le_of_not_gt fun l => nq ⟨h,l⟩) k.2)
      rw [e.1,e.2]; ring
    · intro x k
      rcases k.1.eq_or_lt with h|h
      · simp [(side x k h.symm).1]
      exact sub_nonneg.mpr (ab x k h).le
    · exact fun x k h => sub_pos.mpr (ab x k h)
    · intro x _
      rw [arc_lap,sol]
    · intro x q
      rw [arc_lap,lap_sub (a:=A-B) (b:=C-D) (ea.1.sub eb.1) (ec.1.sub ed.1),lap_sub ec.1 ed.1]
      obtain ⟨cd,ac,bd⟩ := order x q
      have r := rhs_four_pos (Nat.cast_pos.mpr hd) (ed.2.1 x) ac bd cd
      have s := sol x
      simp only [U,comparisonPotential,TiltedSphere.restrictToSphere,Pi.sub_apply] at s ⊢
      linear_combination r - s + ec.2.2 x - ed.2.2 x + (d:ℝ)*mul_log_secant_slope (ec.2.1 x) (ed.2.1 x)
  intro x q
  have k : x ∈ TiltedSphere.closedWedge a height := ⟨q.1.le,q.2.le⟩
  have h := cmp x k
  simp only [Pi.sub_apply] at h
  obtain ⟨cd,ac,bd⟩ := order x q
  exact ⟨sub_nonneg.mp h,square_gap (ec.2.1 x).le (ed.2.1 x).le bd (ab x k q.1) (by linarith)⟩
end

section
open Set MeasureTheory

variable {d : ℕ}
noncomputable def folded (a : unitSphere d) (A B C D : ambientSpace d → ℝ) (x : unitSphere d) :=
  max (TiltedSphere.axisHeight a x) 0 * max (height x) 0 *
    (A x.val^2 - B x.val^2 - C x.val^2 + D x.val^2)

def isCrossed (a : unitSphere d) (V : unitSphere d → ℝ) (A B C D : ambientSpace d → ℝ) : Prop :=
  classicalSolution V A ∧ classicalSolution V B ∧ classicalSolution V C ∧ classicalSolution V D ∧
  (∀ x ∈ TiltedSphere.closedWedge a height, TiltedSphere.axisHeight a x = 0 →
    A x.val = B x.val ∧ C x.val = D x.val) ∧
  (∀ x ∈ TiltedSphere.closedWedge a height, height x = 0 → A x.val = C x.val ∧ B x.val = D x.val) ∧
  (∀ x ∈ TiltedSphere.closedWedge a height, 0 < TiltedSphere.axisHeight a x → B x.val < A x.val) ∧
  (∀ x ∈ TiltedSphere.openWedge a height, D x.val < C x.val ∧ C x.val < A x.val ∧ D x.val < B x.val) ∧
  (TiltedSphere.openWedge a height).Nonempty ∧ (∫ x, folded a A B C D x ∂sigma d) = 0

theorem no_cross (hd : 0 < d) {a : unitSphere d} {V : unitSphere d → ℝ} (cv : Continuous V)
    {A B C D : ambientSpace d → ℝ} (cross : isCrossed a V A B C D) : False := by
  obtain ⟨ea,eb,ec,ed,s,e,b,o,⟨p,hp⟩,zero⟩ := cross
  have cmp := compare_differences hd a cv ea eb ec ed s e b o
  have pos (x : unitSphere d) (h : x ∈ TiltedSphere.openWedge a height) : 0 < folded a A B C D x :=
    mul_pos (mul_pos (lt_max_of_lt_left h.1) (lt_max_of_lt_left h.2)) (cmp x h).2
  have co : Continuous (folded a A B C D) := by
    have := ea.1.continuous
    have := eb.1.continuous
    have := ec.1.continuous
    have := ed.1.continuous
    unfold folded TiltedSphere.axisHeight height
    fun_prop
  refine (integral_pos_of_integrable_nonneg_nonzero co
    (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_ (pos p hp).ne').ne' zero
  intro x
  rcases le_or_gt (TiltedSphere.axisHeight a x) 0 with l|l
  · simp [folded,max_eq_right l]
  rcases le_or_gt (height x) 0 with h|h
  · simp [folded,max_eq_right h]
  exact (pos x ⟨l,h⟩).le
end

end TiltedSphere
