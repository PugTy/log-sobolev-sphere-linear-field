import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Establish the strict partition function tangent inequality. Evaluate a smooth exponential counterexample above two. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin

open Filter Topology
def band (d : ℕ) (s : ℝ) := ∫ x, Real.exp (s*height x)*(1-height x^2) ∂sigma d
lemma partition_d (d : ℕ) (s : ℝ) :
    HasDerivAt (fun t => (d:ℝ)*partitionFunction d t) (s*band d s) s := by
  let F := fun t (x : unitSphere d) => Real.exp (t*height x)
  let D := fun t (x : unitSphere d) => Real.exp (t*height x)*height x
  have c (t) : Continuous (D t) := by unfold D height; fun_prop
  have b : ∀ᵐ x ∂sigma d, ∀ t ∈ Ioo (s-1) (s+1), ‖D t x‖ ≤ Real.exp (|s|+1) := by
    filter_upwards with x t ht
    have a := abs_height_le_one x
    have u : |t| ≤ |s|+1 := abs_le.mpr
      ⟨by linarith [ht.1,neg_le_abs s],by linarith [ht.2,le_abs_self s]⟩
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le a).trans (Real.exp_le_exp.mpr ?_)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact
      (mul_le_of_le_one_right (abs_nonneg _) a).trans u)
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=s) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (weight_cont d t).aestronglyMeasurable)
    (cont_int (weight_cont d s)) (c s).aestronglyMeasurable b (integrable_const _)
    (ae_of_all _ fun x t _ => by simpa [D,F,mul_comm] using
      ((hasDerivAt_id' t).mul_const (height x)).exp)).2
  have j : Continuous (fun x : unitSphere d => Real.exp (s*height x)*(1-height x^2)) := by unfold height; fun_prop
  have w : s*band d s - d*(∫ x, D s x ∂sigma d) = 0 := by
    unfold band
    rw [← integral_const_mul,← integral_const_mul,← integral_sub
      ((cont_int j).const_mul _) ((cont_int (c s)).const_mul _),← tilt_balance d s]
    apply integral_congr_ae
    filter_upwards with x
    unfold D
    ring
  rw [sub_eq_zero.mp w]
  exact e.const_mul _
end Spin
end

section
open MeasureTheory Set

namespace Spin

lemma band_even (d : ℕ) (s : ℝ) :
    band d s = ∫ x, Real.cosh (s*height x)*(1-height x^2) ∂sigma d := by
  have e : band d (-s) = band d s := by
    have w := spin_mean (LinearIsometryEquiv.neg ℝ (E:=ambientSpace d))
      (fun y => Real.exp (s*y 0)*(1-y 0^2)) (by fun_prop)
    refine Eq.trans (integral_congr_ae ?_) w
    filter_upwards with x
    change Real.exp (-s*height x)*(1-height x^2) = Real.exp (s*(-height x))*(1-(-height x)^2)
    ring_nf
  have c (t : ℝ) : Continuous (fun x : unitSphere d => Real.exp (t*height x)*(1-height x^2)) := by
    unfold height; fun_prop
  rw [show band d s = (band d s+band d (-s))/2 by rw [e]; ring]
  unfold band
  rw [← integral_add (cont_int (c s)) (cont_int (c (-s))),← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.cosh_eq,neg_mul]
  ring
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped RealInnerProductSpace
lemma band_strict {d : ℕ} (hd : 0 < d) {s t : ℝ} (h : |s| < |t|) :
    band d s < band d t := by
  let b : ambientSpace d := EuclideanSpace.single ⟨1,by omega⟩ 1
  have j : (0 : Fin (d+1)) ≠ ⟨1,by omega⟩ := by intro e; have := congrArg Fin.val e; simp at this
  have o : ⟪(pole d).val,b⟫ = 0 := by
    simp [pole,b,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,j]
  obtain ⟨y,_,e⟩ := path_pt o (by simp [b]) (t:=1/2) (by
    constructor <;> norm_num)
  rw [pole_height] at e
  let F := fun r (x : unitSphere d) => Real.cosh (r*height x)*(1-height x^2)
  have c (r) : Continuous (F r) := by unfold F height; fun_prop
  rw [band_even,band_even,← sub_pos,← integral_sub (cont_int (c t)) (cont_int (c s))]
  refine integral_pos_of_integrable_nonneg_nonzero ((c t).sub (c s))
    (cont_int ((c t).sub (c s))) (fun x => ?_) (x:=y) ?_
  · change 0 ≤ F t x - F s x
    unfold F
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_right
    · rw [Real.cosh_le_cosh,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    nlinarith [abs_height_le_one x,sq_abs (height x),abs_nonneg (height x)]
  · change F t y - F s y ≠ 0
    unfold F
    rw [e]
    apply ne_of_gt
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_right _ (by norm_num)
    rw [Real.cosh_lt_cosh,abs_mul,abs_mul]
    exact mul_lt_mul_of_pos_right h (by norm_num)
end Spin
end

section
open MeasureTheory Set

namespace Spin

lemma tangent {d : ℕ} (hd : 0 < d) {s k : ℝ} (h : |s| < k) :
    (k^2-s^2)*band d s/2 < d*(partitionFunction d k-partitionFunction d s) := by
  let F := fun t => d*partitionFunction d t - t^2*band d s/2
  have e (t) : HasDerivAt F (t*(band d t-band d s)) t := by
    unfold F
    convert (partition_d d t).sub ((((hasDerivAt_id' t).pow 2).mul_const
      (band d s)).div_const 2) using 1
    norm_num
    ring
  obtain ⟨t,ht,m⟩ := exists_hasDerivAt_eq_slope F _ h
    (fun x _ => (e x).continuousAt.continuousWithinAt) (fun x _ => e x)
  have p := mul_pos ((abs_nonneg s).trans_lt ht.1)
    (sub_pos.mpr (band_strict hd (ht.1.trans_le (le_abs_self t))))
  have u := mul_pos p (sub_pos.mpr h)
  rw [(eq_div_iff (sub_pos.mpr h).ne').mp m] at u
  have height : partitionFunction d |s| = partitionFunction d s := by rcases abs_choice s with a|a <;> simp [a,flip_height_coordinate]
  unfold F at u
  rw [height,sq_abs] at u
  linarith

lemma wave_param {k q : ℝ} (hk : 0 < k) (p : 2 < q) :
    let t := -2*k/q
    |k+2*t| < k ∧ (k^2-(k+2*t)^2)/2 = (q-2)*t^2 := by
  let t := -2*k/q
  have a : 0 < q := by linarith
  have b : t < 0 := div_neg_of_neg_of_pos (by linarith) a
  have e : (k^2-(k+2*t)^2)/2 = (q-2)*t^2 := by
    unfold t
    field_simp
    ring
  refine ⟨?_,e⟩
  change |k+2*t| < k
  nlinarith [sq_abs (k+2*t),mul_pos (sub_pos.mpr p) (sq_pos_of_neg b)]

lemma wave_data (d : ℕ) (k t : ℝ) :
    (∫ x : unitSphere d, exponentialMode 1 t x.val ^ 2 ∂tiltedLaw d k) = partitionFunction d (k+2*t)/partitionFunction d k ∧
    (∫ x : unitSphere d, ‖tangentGradient (exponentialMode 1 t) x‖ ^ 2 ∂tiltedLaw d k) =
      t^2*band d (k+2*t)/partitionFunction d k := by
  constructor
  · rw [integral_tilted_law]
    simp_rw [line_density]
    rw [integral_const_mul,one_pow,one_div,inv_mul_eq_div]
    rfl
  rw [integral_tilted_law,band,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_norm,← mul_assoc, mul_comm (t^2),← mul_assoc,line_density]
  ring

lemma wave_test (d : ℕ) {q : ℝ} (p : 2 < q) (k : ℝ) :
    (∫ x : unitSphere d, |exponentialMode 1 (-2*k/q) x.val|^q ∂tiltedLaw d k) = 1 := by
  have h : q ≠ 0 := by linarith
  rw [integral_tilted_law]
  calc
    _ = ∫ x : unitSphere d, Real.exp (-k*height x) / partitionFunction d k ∂sigma d := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [exponentialMode,one_mul,abs_of_pos (Real.exp_pos _),Real.rpow_def_of_pos
        (Real.exp_pos _),Real.log_exp,height]
      rw [div_mul_eq_mul_div,← Real.exp_add]
      congr 2
      field_simp
      ring
    _ = 1 := by
      rw [integral_div]
      change partitionFunction d (-k) / partitionFunction d k = 1
      rw [flip_height_coordinate,div_self (partition_function_pos _ _).ne']
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped ContDiff
theorem above {d : ℕ} {k q : ℝ} (hd : 0 < d) (hk : 0 < k) (p : 2 < q) :
    ∃ f : ambientSpace d → ℝ, ContDiff ℝ ∞ f ∧ ¬ beck k q (fun x => f x.val) (tangentGradient f) := by
  let t := -2*k/q
  refine ⟨exponentialMode 1 t,cont_diff_wave _ _,?_⟩
  unfold beck
  have a : (∫ x : unitSphere d, |exponentialMode 1 t x.val|^q ∂tiltedLaw d k) = 1 := wave_test d p k
  rw [a,Real.one_rpow,(wave_data d k t).1,(wave_data d k t).2,not_le]
  have height := partition_function_pos d k
  have b := sub_pos.mpr p
  have w : |k+2*t| < k ∧ (k^2-(k+2*t)^2)/2 = (q-2)*t^2 := wave_param hk p
  have h := tangent hd w.1
  rw [mul_div_right_comm,w.2] at h
  field_simp
  rw [mul_comm t (2:ℝ)]
  linarith
end Spin
end

end TiltedSphere
