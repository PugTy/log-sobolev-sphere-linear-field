import TiltedSphere.Analysis.HeightMinimum
import TiltedSphere.Main.TheoremOne

/-! Recover the height density and smooth axial profiles. Relate the differential equation on the sphere to its interval form. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set
open scoped ContDiff

namespace HeightField
def fieldBeta (d : ℕ) (x : ℝ) := profileWeight x ^ ((d:ℝ)/2-1)
def fieldVol (d : ℕ) := ∫ x in fieldBand, fieldBeta d x
lemma field_beta_pos (d : ℕ) {x : ℝ} (h : x ∈ profileInterior) : 0 < fieldBeta d x :=
  Real.rpow_pos_of_pos (profile_weight_pos h) _
lemma field_beta_cont (d : ℕ) : ContinuousOn (fieldBeta d) profileInterior :=
  (show ContinuousOn profileWeight profileInterior by unfold profileWeight; fun_prop).rpow_const (fun _ hx => Or.inl (profile_weight_pos hx).ne')
lemma field_beta_int {d : ℕ} (hd : 0 < d) : IntegrableOn (fieldBeta d) fieldBand := by
  have i := intervalIntegral.integrableOn_deriv_of_nonneg
    (g':=fun x => 1/Real.sqrt (1-x^2))
    (Real.continuous_arcsin.continuousOn (s:=fieldBand))
    (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne) (fun _ _ => by positivity)
  rw [fieldBand,integrableOn_Icc_iff_integrableOn_Ioo]
  apply (i.mono_set Ioo_subset_Ioc_self).mono'
    ((field_beta_cont d).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (field_beta_pos d hx),one_div,Real.sqrt_eq_rpow,← Real.rpow_neg (show 0 ≤ 1-x^2 from (profile_weight_pos hx).le)]
  have u : (d:ℝ) ≥ 1 := by exact_mod_cast hd
  exact Real.rpow_le_rpow_of_exponent_ge (profile_weight_pos hx) (by unfold profileWeight; nlinarith [sq_nonneg x])
    (by linarith)
lemma field_beta_nonneg (d : ℕ) : ∀ᵐ x ∂volume.restrict fieldBand, 0 ≤ fieldBeta d x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact Real.rpow_nonneg (by unfold profileWeight; nlinarith [hx.1,hx.2]) _
lemma field_vol_pos {d : ℕ} (hd : 0 < d) : 0 < fieldVol d := by
  have n := field_beta_nonneg d
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) ?_
  intro e
  have h := (integral_eq_zero_iff_of_nonneg_ae n (field_beta_int hd)).mp e.symm
  have height : volume profileInterior = 0 := by
    have r := ae_iff.mp h
    rw [Measure.restrict_apply' measurableSet_Icc] at r
    apply measure_mono_null _ r
    exact fun x hx => ⟨(field_beta_pos d hx).ne',Ioo_subset_Icc_self hx⟩
  exact (isOpen_Ioo.measure_ne_zero volume (show profileInterior.Nonempty from ⟨0,by norm_num [profileInterior]⟩)) height

lemma field_flux_int {d : ℕ} (hd : 0 < d) {f F : ℝ → ℝ} (c : ContinuousOn f fieldBand)
    (u : ContinuousOn F fieldBand)
    (h : ∀ x ∈ profileInterior, HasDerivAt (fun y => fluxWeight d y*f y) (fieldBeta d x*F x) x) :
    (∫ x in fieldBand, fieldBeta d x*F x) = 0 := by
  have p : 0 < (d:ℝ)/2 := by positivity
  have b : Continuous (fluxWeight d) :=
    (Real.continuous_rpow_const p.le).comp (show Continuous profileWeight by unfold profileWeight; fun_prop)
  have l : (-1:ℝ) ≤ 1 := by norm_num
  have i := (intervalIntegrable_iff_integrableOn_Icc_of_le l).mpr
    ((field_beta_int hd).mul_continuousOn u isCompact_Icc)
  rw [fieldBand,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l (b.continuousOn.mul c) h i]
  norm_num [fluxWeight,profileWeight,Real.zero_rpow p.ne']
end HeightField
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace HeightField
def fieldAgrees (d : ℕ) (F : ℝ → ℝ) :=
  (∫ x in fieldBand, fieldBeta d x*F x) = fieldVol d * ∫ x : unitSphere d, F (height x) ∂sigma d
variable {d : ℕ} {F G : ℝ → ℝ}
lemma fieldAgrees.scale (e : fieldAgrees d F) (a : ℝ) : fieldAgrees d (fun x => a*F x) := by
  unfold fieldAgrees
  simp_rw [mul_left_comm (fieldBeta d _) a,integral_const_mul]
  rw [show (∫ x in fieldBand, fieldBeta d x*F x) = _ from e]
  ring
lemma fieldAgrees.add (hd : 0 < d) (e : fieldAgrees d F) (j : fieldAgrees d G)
    (u : ContinuousOn F fieldBand) (v : ContinuousOn G fieldBand) :
    fieldAgrees d (fun x => F x+G x) := by
  unfold fieldAgrees at *
  simp_rw [mul_add]
  rw [integral_add ((field_beta_int hd).mul_continuousOn u isCompact_Icc)
    ((field_beta_int hd).mul_continuousOn v isCompact_Icc),
    integral_add (cont_int (field_height_cont d u)) (cont_int (field_height_cont d v)),e,j,mul_add]
lemma fieldAgrees.const (d : ℕ) (a : ℝ) : fieldAgrees d (fun _ => a) := by
  simp [fieldAgrees,fieldVol,integral_mul_const]

lemma field_stein (hd : 0 < d) (c : ContDiffOn ℝ ∞ F fieldBand) :
    fieldAgrees d (fun t => (1-t^2)*fieldSlope F t-d*t*F t) := by
  have cf := c.continuousOn
  have cd := field_slope_cont c
  have h := smooth_weak_gradient d (fun _ => 1) contDiff_const
  have e := h.2.2.2 (pole d).val _ (field_lift_smooth d c)
  have g : (∫ x : unitSphere d, (1-height x^2)*fieldSlope F (height x)-d*height x*F (height x) ∂sigma d) = 0 := by
    have z0 : tangentGradient (fun _ : ambientSpace d => 1) = fun _ => 0 := by ext; simp [tangentGradient,gradient]
    rw [z0] at e
    simp only [inner_zero_left,mul_zero,integral_zero,restrictToSphere,one_mul,field_grad_lift c,
      real_inner_smul_left,field_dir_pole,fieldLift,field_lift_val] at e
    rw [← neg_eq_zero,← integral_neg]
    refine Eq.trans (integral_congr_ae ?_) e.symm
    filter_upwards with x
    simp [pole,height,EuclideanSpace.inner_single_right]
    ring
  unfold fieldAgrees
  rw [g,mul_zero]
  apply field_flux_int hd cf (by fun_prop)
  intro x hx
  have t := (c.differentiableOn (by simp) _ (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have p := (has_deriv_at_flux_weight d hx).mul t
  apply p.congr_deriv
  have j : fluxWeight d x = fieldBeta d x*(1-x^2) := by
    unfold fluxWeight fieldBeta
    rw [← show profileWeight x = 1-x^2 from rfl,← Real.rpow_add_one (profile_weight_pos hx).ne',sub_add_cancel]
  rw [j]
  unfold fieldBeta fieldSlope
  ring

lemma field_power (hd : 0 < d) (n : ℕ) : fieldAgrees d (fun t => t^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using fieldAgrees.const d 1
  | one =>
    have e := field_stein hd (F:=fun _ => 1) contDiffOn_const
    have u (x : ℝ) : fieldSlope (fun _ => 1) x = 0 := by simp [fieldSlope]
    simp only [u,mul_zero,zero_sub,mul_one] at e
    convert e.scale (-(d:ℝ)⁻¹) using 1
    ext x; field_simp
  | more n ih _ =>
    let f := fun t : ℝ => t^(n+1)
    have c : ContDiffOn ℝ ∞ f fieldBand := by unfold f; fun_prop
    have e := field_stein hd c
    have w := (ih.scale (n+1:ℝ)).add hd (e.scale (-1)) (by fun_prop)
      (by have := field_slope_cont c; have := c.continuousOn; fun_prop)
    have u (x : ℝ) (hx : x ∈ fieldBand) :
        fieldSlope f x = ((n:ℝ)+1)*x^n := by
      simpa using ((hasDerivAt_pow (n+1) x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (show (-1:ℝ)<1 by norm_num) x hx))
    have v (x : ℝ) (hx : x ∈ fieldBand) :
        ((d:ℝ)+n+1)⁻¹*((n+1:ℝ)*x^n + -1*((1-x^2)*fieldSlope f x-d*x*f x)) = x^(n+2) := by
      rw [u x hx]
      unfold f
      field_simp
      ring
    have height := w.scale ((d:ℝ)+n+1)⁻¹
    unfold fieldAgrees at height ⊢
    refine Eq.trans (setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)) (height.trans ?_)
    · simp only [v x hx]
    congr 1
    apply integral_congr_ae
    filter_upwards with x using v _ (abs_le.mp (abs_height_le_one x))
end HeightField

namespace HeightField
open Polynomial
lemma field_polynomial {d : ℕ} (hd : 0 < d) (p : ℝ[X]) : fieldAgrees d (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q e f =>
    simp only [eval_add]
    exact e.add hd f p.continuous.continuousOn q.continuous.continuousOn
  | monomial n a =>
    simp only [eval_monomial]
    exact (field_power hd n).scale a

theorem field_height_int {d : ℕ} (hd : 0 < d) {F : ℝ → ℝ} (c : ContinuousOn F fieldBand) :
    fieldAgrees d F := by
  have cmp (ε : ℝ) (p : 0 < ε) :
      |(∫ x in fieldBand, fieldBeta d x*F x) - fieldVol d * ∫ x : unitSphere d, F (height x) ∂sigma d| ≤ 2*fieldVol d*ε := by
    obtain ⟨q,h⟩ := exists_polynomial_near_of_continuousOn _ _ F c ε p
    have e := field_polynomial hd q
    unfold fieldAgrees at e
    have v := field_beta_int hd
    have g := q.continuous.continuousOn (s:=fieldBand)
    have i := v.mul_continuousOn g isCompact_Icc
    have j := v.mul_continuousOn c isCompact_Icc
    have a : |(∫ x in fieldBand, fieldBeta d x*q.eval x) - ∫ x in fieldBand, fieldBeta d x*F x| ≤
        fieldVol d*ε := by
      rw [← integral_sub i j,fieldVol,← integral_mul_const,← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (v.mul_const ε)
      filter_upwards [field_beta_nonneg d,ae_restrict_mem measurableSet_Icc] with x hx m
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (h _ m).le hx
    have b : |(∫ x : unitSphere d, q.eval (height x) ∂sigma d) - ∫ x : unitSphere d, F (height x) ∂sigma d| ≤ ε := by
      rw [← integral_sub (cont_int (field_height_cont d g)) (cont_int (field_height_cont d c)),
        ← Real.norm_eq_abs]
      refine le_trans (norm_integral_le_of_norm_le (integrable_const ε) ?_) (by simp)
      exact ae_of_all _ fun x => (h _ (abs_le.mp (abs_height_le_one x))).le
    have l := mul_le_mul_of_nonneg_left b (field_vol_pos hd).le
    rw [← abs_of_pos (field_vol_pos hd),← abs_mul,abs_of_pos (field_vol_pos hd)] at l
    exact abs_le.mpr ⟨by linarith [(abs_le.mp a).2,(abs_le.mp l).1],
      by linarith [(abs_le.mp a).1,(abs_le.mp l).2]⟩
  unfold fieldAgrees
  by_contra h
  have p := abs_pos.mpr (sub_ne_zero.mpr h)
  have q := field_vol_pos hd
  have t := cmp (_/(4*fieldVol d)) (div_pos p (by positivity))
  field_simp at t
  linarith
end HeightField
end

section
open Set MeasureTheory Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {a : unitSphere d} {g : ambientSpace d → ℝ} {B : ℝ → ℝ} {ρ c : ℝ}
lemma field_lat {v : SobolevPair d} (cg : Continuous g) (ae : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val)
    (ax : fieldAxial v.1) (x y : unitSphere d) (e : height x = height y) : g x.val = g y.val := by
  obtain ⟨p,hp⟩ := ax
  let R := (ℝ ∙ (x.val-y.val))ᗮ.reflection
  have fix : R (pole d).val = (pole d).val :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr
      (by rw [inner_sub_right]; change axisHeight (pole d) x-axisHeight (pole d) y = 0
          rw [pole_height,pole_height,e,sub_self]))
  have inv (w : unitSphere d) : height (act R w) = height w := by
    have r := R.inner_map_map (pole d).val w.val
    rw [fix] at r
    rw [← pole_height,← pole_height w]
    exact r
  have h : ∀ᵐ w ∂sigma d, g w.val = |p (height w)| := by
    filter_upwards [ae,hp] with w hw ew
    rw [← hw,ew]
  have C : Continuous (restrictToSphere g) := cg.comp continuous_subtype_val
  have q := (C.ae_eq_iff_eq (C.comp (act_cont R)) (μ:=sigma d)).mp (by
    filter_upwards [h,(sigma_invariant R).quasiMeasurePreserving.ae h] with w l r
    change g w.val = g (act R w).val
    rw [l,r,inv])
  have t := congrFun q x
  change g x.val = g (R x.val) at t
  rwa [show R x.val = y.val from reflection_sub (by simp)] at t

def fieldForce (ρ c : ℝ) (B f : ℝ → ℝ) (t : ℝ) :=
  -(ρ*(f t*Real.log (f t))+(c-B t/4)*f t)
lemma field_gain {f : ℝ → ℝ} (cb : ContDiffOn ℝ ∞ B fieldBand)
    (h : ProfileEquation d f (fieldForce ρ c B f)) (p : ∀ x ∈ fieldBand, 0 < f x) :
    ContDiffOn ℝ ∞ f fieldBand := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using h.cont
  | succ n ih =>
    apply profile_regularity_succ n h
    exact ((contDiffOn_const.mul (ih.mul (ih.log fun x hx => (p x hx).ne'))).add
      ((contDiffOn_const.sub ((contDiffOn_infty.mp cb n).div_const 4)).mul ih)).neg

lemma field_profile (hd : 0 < d) (cb : ContDiffOn ℝ ∞ B fieldBand)
    (h : fieldSol ρ (fieldCoeff B c) g)
    (lat : ∀ x y, axisHeight (pole d) x = axisHeight (pole d) y → g x.val = g y.val) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f fieldBand ∧ (∀ t ∈ fieldBand, 0 < f t) ∧
      restrictToSphere g = f ∘ axisHeight (pole d) := by
  let a := pole d
  have p := h.2.1
  obtain ⟨b,hb⟩ := height_range hd a (show (0:ℝ) ∈ profileInterval by norm_num [profileInterval])
  change ⟪a.val,b.val⟫ = 0 at hb
  let f := g ∘ meridianPath a b.val
  have e : restrictToSphere g = f ∘ axisHeight a := by
    funext x
    have j : |axisHeight a x| ≤ 1 := by
      simpa [axisHeight] using abs_real_inner_le_norm a.val x.val
    obtain ⟨y,hy,r⟩ := path_pt hb (norm_val_eq_one b) (abs_le.mp j)
    exact (lat x y r.symm).trans (congrArg g hy)
  have pf (t) (ht : t ∈ profileInterval) : 0 < f t := by
    obtain ⟨x,hx,_⟩ := path_pt hb (norm_val_eq_one b) ht
    exact (p x).trans_eq (congrArg g hx)
  have ct (t) (ht : t ∈ profileInterior) : ContDiffAt ℝ 2 f t :=
    h.1.contDiffAt.comp t (cont_diff_at_meridian_path a b.val ht)
  refine ⟨f,field_gain (d:=d) (ρ:=ρ) (c:=c) cb ?_ pf,pf,e⟩
  refine ⟨Nat.cast_pos.mpr hd,(h.1.continuous.comp (continuous_meridian_path a b.val)).continuousOn,
    fun t ht => (ct t ht).differentiableAt (by norm_num),
    fun t ht => ((ct t ht).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero,
    ?_,profile_flux hd h.1 ?_⟩
  · intro t ht
    obtain ⟨x,rfl⟩ := height_range hd a (Ioo_subset_Icc_self ht)
    have eq := h.2.2 x
    rw [← arc_lap,e,radial_trace a x (ct _ ht),fieldCoeff,← pole_height x] at eq
    have v : g x.val = f (axisHeight a x) := congrFun e x
    rw [v] at eq
    exact neg_eq_iff_eq_neg.mp eq
  intro t ht
  obtain ⟨x,hx,r⟩ := path_pt hb (norm_val_eq_one b) ht
  obtain ⟨y,hy,s⟩ := path_pt (a:=a) (b:= -b.val) (by simp [hb]) (by simp) ht
  simp only [Function.comp_apply,← hx,← hy]
  exact lat x y (r.trans s.symm)
end HeightField
end

end TiltedSphere
