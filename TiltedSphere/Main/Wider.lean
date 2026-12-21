import TiltedSphere.Analysis.HeightLaw
import TiltedSphere.Analysis.HeightMinimum
import TiltedSphere.Main.Localization
import TiltedSphere.Main.TheoremOne

/-! Apply localization to conditional height laws. Exhaust the open interval and recover every weak competitor by scaling. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace HeightField
variable {d : ℕ} {f : ℝ → ℝ} {l r : ℝ}
def fieldVec (f : ℝ → ℝ) (x : unitSphere d) := fieldSlope f (height x) • fieldDir x
lemma field_vec_h (d : ℕ) (c : ContDiffOn ℝ ∞ f fieldBand) :
    isWeakGradient (fun x : unitSphere d => f (height x)) (fieldVec f) := by
  apply (smooth_weak_gradient d _ (field_lift_smooth d c)).transfer
  · exact ae_of_all _ fun x => by simp [restrictToSphere,fieldLift]
  exact ae_of_all _ (field_grad_lift c)
def fieldKin (f : ℝ → ℝ) (x : ℝ) := (1-x^2)*fieldSlope f x^2
lemma field_vec_sq (f : ℝ → ℝ) (x : unitSphere d) : ‖fieldVec f x‖^2 = fieldKin f (height x) := by
  have n : ‖fieldDir x‖^2 = 1-height x^2 := by
    rw [fieldDir,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp [pole,height,EuclideanSpace.inner_single_left]; ring
  rw [fieldVec,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,n,fieldKin,mul_comm]
lemma field_fixed_h (d : ℕ) (a : ℝ) : isWeakGradient (fun _ : unitSphere d => a) (fun _ => 0) := by
  apply (smooth_weak_gradient d (fun _ => a) contDiff_const).transfer (by rfl)
  exact ae_of_all _ fun x => by simp [tangentGradient,gradient]
def fieldStep (t y : ℝ) : ℝ := if t < y then 1 else if y < t then 0 else 1/2
lemma field_cut_h (hd : 0 < d) (c : ContDiffOn ℝ ∞ f fieldBand) {t : ℝ} (ht : t ∈ fieldBand) :
    isWeakGradient (fun x : unitSphere d => fieldStep t (height x)*(f (height x)-f t))
      (fun x => fieldStep t (height x) • fieldVec f x) := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (field_slope_cont c)
  have p := (norm_nonneg _).trans (b t ht)
  have k : 0 < K+1 := by linarith
  have h : isWeakGradient (fun x : unitSphere d => f (height x)-f t) (fieldVec f) := by
    simpa [sub_eq_add_neg] using (field_vec_h d c).linear (field_fixed_h d (f t)) (-1)
  have u := field_vec_h d (f:=fun y => (K+1)*(y-t)) (by fun_prop)
  have g := isWeakGradient.gate (weak_gradient_modulus hd) h u (by
    intro x
    by_cases e : height x = t
    · simp [e]
    left
    have j := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (c.differentiableOn (by simp)) b ht (abs_le.mp (abs_height_le_one x))
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at j
    rw [abs_mul,abs_of_pos k]
    exact j.trans_lt (mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr (sub_ne_zero.mpr e))))
  have e (y : ℝ) : 1/2*(1+polarity ((K+1)*(y-t))) = fieldStep t y := by
    unfold polarity fieldStep
    have neg : (K+1)*(y-t) < 0 ↔ y-t < 0 := by
      constructor
      · exact fun a => lt_of_not_ge fun b => a.not_ge (mul_nonneg k.le b)
      exact mul_neg_of_pos_of_neg k
    simp only [mul_pos_iff_of_pos_left k,neg,sub_pos,sub_neg]
    split_ifs <;> norm_num
  apply (h.half g 1).transfer
  · exact ae_of_all _ fun x => by dsimp only; rw [← e]; ring
  exact ae_of_all _ fun x => by dsimp only; rw [← e]; module
def fieldClip (l r y : ℝ) := max l (min y r)
def fieldTrunc (l r : ℝ) (f : ℝ → ℝ) (x : unitSphere d) :=
  (fieldStep l (height x)-fieldStep r (height x)) • fieldVec f x
lemma field_clamp_h (hd : 0 < d) (c : ContDiffOn ℝ ∞ f fieldBand)
    (a : l ∈ fieldBand) (b : r ∈ fieldBand) (e : l < r) :
    isWeakGradient (fun x : unitSphere d => f (fieldClip l r (height x))) (fieldTrunc l r f) := by
  apply ((field_fixed_h d (f l)).linear ((field_cut_h hd c a).linear (field_cut_h hd c b) (-1)) 1).transfer
  · filter_upwards with x
    dsimp only [fieldClip,fieldStep]
    rcases lt_trichotomy (height x) l with u|u|u
    · simp [u.trans e,u.not_gt,u,(u.trans e).not_gt,min_eq_left (u.trans e).le,max_eq_left u.le]
    · simp [u,e,e.not_gt,min_eq_left e.le]
    rcases lt_trichotomy (height x) r with v|v|v
    · simp [u,v,v.not_gt,min_eq_left v.le,max_eq_right u.le]
    · simp [v,e,max_eq_right e.le]
    simp [u,v,min_eq_right v.le,max_eq_right e.le]

  filter_upwards with x
  dsimp only [fieldTrunc]
  module
lemma field_trunc_bound (f : ℝ → ℝ) (x : unitSphere d) (e : l < r) :
    ‖fieldTrunc l r f x‖^2 ≤ fieldKin f (height x) ∧ (height x ∉ Icc l r → fieldTrunc l r f x = 0) := by
  constructor
  · rw [← field_vec_sq,fieldTrunc,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    apply mul_le_of_le_one_left (sq_nonneg _)
    unfold fieldStep
    split_ifs <;> norm_num
  intro h
  simp only [mem_Icc] at h
  unfold fieldTrunc fieldStep
  split_ifs <;> simp
  all_goals grind
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
variable {d : ℕ} {u : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
lemma field_linear_all (hd : 0 < d) (k : ℝ) (h : isWeakGradient u G) : 0 ≤ weakGap k d u G := by
  rcases le_total 0 k with p|p
  · exact (sharp_log_sobolev hd p).1 _ _ h
  let R := LinearIsometryEquiv.neg ℝ (E:=ambientSpace d)
  have e (f : unitSphere d → ℝ) : (∫ x, f (act R x) ∂tiltedLaw d (-k)) = ∫ x, f x ∂tiltedLaw d k := by
    rw [integral_tilted_law,integral_tilted_law,flip_height_coordinate,← int_act R (fun x => Real.exp (k*height x)/partitionFunction d k*f x)]
    simp [height,act,R]
  have a := (sharp_log_sobolev hd (neg_nonneg.mpr p)).1 _ _ (h.pull R)
  unfold weakGap entropy at *
  simp only [LinearIsometryEquiv.norm_map,Function.comp_apply] at a
  rw [e (fun x => ‖G x‖^2),e (fun x => u x^2*Real.log (u x^2)),e (fun x => u x^2)] at a
  exact a

def fieldTiltAvg (k : ℝ) (u : unitSphere d → ℝ) := ∫ x, Real.exp (k*height x)*u x ∂sigma d
lemma field_tilt_eq (k : ℝ) (u : unitSphere d → ℝ) :
    (∫ x, u x ∂tiltedLaw d k) = fieldTiltAvg k u/partitionFunction d k := by
  rw [integral_tilted_law]
  simp_rw [div_mul_eq_mul_div,integral_div]
  rfl
def fieldTangent (M x : ℝ) := x*Real.log x - (Real.log M+1)*x + M
lemma field_tangent_pos {M x : ℝ} (p : 0 < M) (q : 0 < x) : 0 ≤ fieldTangent M x := by
  have a := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne',le_sub_iff_add_le] at a
  unfold fieldTangent
  nlinarith [(le_div_iff₀ q).mp a]
lemma field_tilt_pos (k : ℝ) (c : Continuous u) (p : ∀ x, 0 < u x) :
    0 < (∫ x, u x^2 ∂tiltedLaw d k) := by
  rw [field_tilt_eq]
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero ((weight_cont d k).mul (c.pow 2))
    (cont_int ((weight_cont d k).mul (c.pow 2))) (fun x => by positivity)
    (x:=pole d) (by have := p (pole d); positivity)) (partition_function_pos d k)
def fieldDebit (k M : ℝ) (u : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) (x : unitSphere d) :=
  Real.exp (k*height x)*((d:ℝ)*fieldTangent M (u x^2)-2*‖G x‖^2)
lemma field_calibrate (hd : 0 < d) (k : ℝ) (c : Continuous u) (p : ∀ x, 0 < u x)
    (h : isWeakGradient u G) (M : ℝ) (e : M = ∫ x, u x^2 ∂tiltedLaw d k) :
    Integrable (fieldDebit k M u G) (sigma d) ∧ (∫ x, fieldDebit k M u G x ∂sigma d) ≤ 0 := by
  let w := fun x : unitSphere d => Real.exp (k*height x)
  have i := cont_int (weight_cont d k)
  have j := cont_int ((weight_cont d k).mul (c.pow 2))
  have a := cont_int ((weight_cont d k).mul
    ((c.pow 2).mul ((c.pow 2).log fun x => pow_ne_zero _ (p x).ne')))
  have b := integrable_mul_continuous h.2.1.norm.integrable_sq (weight_cont d k)
  have eq : fieldDebit k M u G = fun x =>
      (d:ℝ)*((w x*(u x^2*Real.log (u x^2))-(Real.log M+1)*(w x*u x^2))+M*w x)
        -2*(w x*‖G x‖^2) := by
    funext x
    unfold fieldDebit fieldTangent w
    ring
  rw [eq]
  have t := a.sub (j.const_mul (Real.log M+1))
  have s := (t.add (i.const_mul M)).const_mul (d:ℝ)
  refine ⟨s.sub (b.const_mul 2),?_⟩
  erw [integral_sub s (b.const_mul 2),integral_const_mul,integral_const_mul,
    integral_add t (i.const_mul M), integral_sub a (j.const_mul _),
    integral_const_mul, integral_const_mul]
  have q := field_linear_all hd k h
  unfold weakGap entropy at q
  rw [← e,field_tilt_eq,field_tilt_eq] at q
  rw [field_tilt_eq] at e
  have z0 := partition_function_pos d k
  have m := (eq_div_iff z0.ne').mp e
  field_simp at q
  change (d:ℝ)*((fieldTiltAvg k (fun x => u x^2*Real.log (u x^2))-
    (Real.log M+1)*fieldTiltAvg k (fun x => u x^2))+M*partitionFunction d k)-
    2*fieldTiltAvg k (fun x => ‖G x‖^2) ≤ 0
  rw [← m]
  linarith
end HeightField
end

section
open MeasureTheory Set Filter Topology

namespace HeightField
def fieldRamp (l r : ℝ) (n : ℕ) (x : ℝ) :=
  max 0 (1-(n:ℝ)*(max (l-x) 0 + max (x-r) 0))
lemma field_ramp_lim (l r x : ℝ) : ∀ᶠ n in atTop, fieldRamp l r n x =
    (Icc l r).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ Icc l r
  · filter_upwards with n
    simp [indicator_of_mem h,fieldRamp,max_eq_right (sub_nonpos.mpr h.1),
      max_eq_right (sub_nonpos.mpr h.2)]
  let δ := max (l-x) 0 + max (x-r) 0
  have p : 0 < δ := by
    unfold δ
    simp [mem_Icc] at h
    grind
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/δ))] with n hn
  rw [indicator_of_notMem h]
  exact max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ p).mp hn).le)

lemma field_ramp_avg {α : Type} [MeasurableSpace α] {μ : Measure α} (l r : ℝ)
    {f height : α → ℝ} (m : Measurable height) (i : Integrable f μ) :
    Tendsto (fun n => ∫ x, f x*fieldRamp l r n (height x) ∂μ) atTop
      (𝓝 (∫ x, (height ⁻¹' Icc l r).indicator f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|) _ i.abs _
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [field_ramp_lim l r (height x)] with n hn
    rw [hn]
    by_cases h : height x ∈ Icc l r <;> simp [h]
  · intro n
    exact (i.aestronglyMeasurable.mul
      ((show Continuous (fieldRamp l r n) by unfold fieldRamp; fun_prop).measurable.comp m).aestronglyMeasurable)
  intro n
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ fieldRamp l r n (height x) from le_max_left ..)]
  exact mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_max_right ..) (le_max_right ..)))))

lemma field_segment {d : ℕ} (hd : 0 < d) {F : ℝ → ℝ} (c : ContinuousOn F fieldBand)
    {l r : ℝ} (s : Icc l r ⊆ fieldBand) :
    (∫ x in Icc l r, fieldBeta d x*F x) =
    fieldVol d * ∫ x : unitSphere d in height ⁻¹' Icc l r, F (height x) ∂sigma d := by
  have a := field_ramp_avg l r measurable_id ((field_beta_int hd).mul_continuousOn c isCompact_Icc)
  have b := (field_ramp_avg l r (show Measurable (height (d:=d)) by unfold height; fun_prop)
    (cont_int (field_height_cont d c))).const_mul (fieldVol d)
  simp only [id_eq,preimage_id_eq,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr s] at a
  rw [← integral_indicator (measurableSet_Icc.preimage
    (show Measurable (height (d:=d)) by unfold height; fun_prop))]
  apply tendsto_nhds_unique a
  apply b.congr'
  filter_upwards with n
  simpa only [fieldAgrees,mul_assoc] using (field_height_int hd (c.mul
    (show Continuous (fieldRamp l r n) by unfold fieldRamp; fun_prop).continuousOn)).symm
end HeightField
end

section
open MeasureTheory Set
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {f V : ℝ → ℝ} {l r m : ℝ}
def fieldReward (d : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  (d:ℝ)*(f t^2*Real.log (f t^2))-2*fieldKin f t
def fieldPayoff (d : ℕ) (f : ℝ → ℝ) (m t : ℝ) :=
  fieldReward d f t - ((d:ℝ)*Real.log m)*f t^2
lemma field_reward_c (d : ℕ) (c : ContDiffOn ℝ ∞ f fieldBand) (p : ∀ t ∈ fieldBand, 0 < f t) :
    ContinuousOn (fieldReward d f) fieldBand := by
  have a := c.continuousOn.pow 2
  exact (continuousOn_const.mul (a.mul (a.log fun x h => pow_ne_zero _ (p x h).ne'))).sub
    (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
      ((field_slope_cont c).pow 2)))
lemma field_transfer_test (hd : 0 < d) {F : ℝ → ℝ} (c : ContinuousOn F fieldBand)
    (s : Icc l r ⊆ fieldBand) (k : ℝ) :
    intervalMoment l r k (fun t => fieldBeta d t * F t) =
    fieldVol d * ∫ x : unitSphere d in height ⁻¹' Icc l r, Real.exp (k*height x)*F (height x) ∂sigma d := by
  rw [← field_segment hd (((continuousOn_const.mul continuousOn_id).rexp
    (f:=fun t : ℝ => k*t)).mul c) s]
  unfold intervalMoment
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma field_test_bound (hd : 0 < d) (k : ℝ) (c : ContDiffOn ℝ ∞ f fieldBand)
    (p : ∀ t ∈ fieldBand, 0 < f t) (s : Icc l r ⊆ fieldBand) (e : l < r) (pm : 0 < m) :
    ∃ C : ℝ, (∫ x : unitSphere d in height ⁻¹' Icc l r,
      Real.exp (k*height x)*(fieldPayoff d f m (height x)-C*(f (height x)^2-m)) ∂sigma d) ≤ 0 := by
  let u := fun x : unitSphere d => f (fieldClip l r (height x))
  have mem (x : unitSphere d) : fieldClip l r (height x) ∈ fieldBand :=
    s ⟨le_max_left ..,max_le e.le (min_le_right ..)⟩
  have cu : Continuous u := c.continuousOn.comp_continuous
    (by unfold fieldClip height; fun_prop) mem
  have pu (x) := p _ (mem x)
  let M := ∫ x, u x^2 ∂tiltedLaw d k
  have q : 0 < M := field_tilt_pos k cu pu
  let C := (d:ℝ)*(Real.log M+1-Real.log m)
  have h := field_clamp_h hd c (s (left_mem_Icc.mpr e.le)) (s (right_mem_Icc.mpr e.le)) e
  obtain ⟨i,b⟩ := field_calibrate hd k cu pu h M rfl
  refine ⟨C,le_trans ?_ b⟩
  have meas := measurableSet_Icc (a:=l) (b:=r) |>.preimage
    (show Measurable (height (d:=d)) by unfold height; fun_prop)
  rw [← integral_indicator meas]
  have cf : ContinuousOn (fieldPayoff d f m) fieldBand :=
    (field_reward_c d c p).sub (continuousOn_const.mul (c.continuousOn.pow 2))
  apply integral_mono ((cont_int ((weight_cont d k).mul (field_height_cont d
    (cf.sub (continuousOn_const.mul ((c.continuousOn.pow 2).sub continuousOn_const)))))).indicator meas) i
  intro x
  obtain ⟨a,g⟩ := field_trunc_bound f x e
  by_cases hx : height x ∈ Icc l r
  · rw [indicator_of_mem (show x ∈ height ⁻¹' Icc l r from hx),fieldDebit]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have ux : u x = f (height x) := by simp [u,fieldClip,min_eq_left hx.2,max_eq_right hx.1]
    rw [ux]
    have j := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (field_tangent_pos q pm)
    unfold fieldTangent at j
    unfold fieldPayoff fieldReward C fieldTangent
    linarith
  rw [indicator_of_notMem (show x ∉ height ⁻¹' Icc l r from hx),fieldDebit,g hx,norm_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (field_tangent_pos q (pow_pos (pu x) _)))
lemma field_interval_test (hd : 0 < d) (k : ℝ) (c : ContDiffOn ℝ ∞ f fieldBand)
    (p : ∀ t ∈ fieldBand, 0 < f t) (s : Icc l r ⊆ fieldBand) (e : l < r) (pm : 0 < m)
    (h : intervalMoment l r k (fun t => fieldBeta d t*(f t^2-m)) = 0) :
    intervalMoment l r k (fun t => fieldBeta d t*fieldPayoff d f m t) ≤ 0 := by
  have a : ContinuousOn (fun t => f t^2-m) fieldBand :=
    (c.continuousOn.pow 2).sub continuousOn_const
  have b : ContinuousOn (fieldPayoff d f m) fieldBand :=
    (field_reward_c d c p).sub (continuousOn_const.mul (c.continuousOn.pow 2))
  rw [field_transfer_test hd a s] at h
  rw [field_transfer_test hd b s]
  obtain ⟨C,j⟩ := field_test_bound hd k c p s e pm
  have i := (cont_int ((weight_cont d k).mul (field_height_cont d a))).integrableOn
    (s:=height ⁻¹' Icc l r)
  have q := (cont_int ((weight_cont d k).mul (field_height_cont d b))).integrableOn
    (s:=height ⁻¹' Icc l r)
  simp_rw [mul_sub (Real.exp _),mul_left_comm (Real.exp _) C] at j
  erw [integral_sub q (i.const_mul C),integral_const_mul,
    (mul_eq_zero.mp h).resolve_left (field_vol_pos hd).ne',mul_zero,sub_zero] at j
  exact mul_nonpos_of_nonneg_of_nonpos (field_vol_pos hd).le j

lemma field_inner_test (hd : 0 < d) (c : ContDiffOn ℝ ∞ f fieldBand)
    (p : ∀ t ∈ fieldBand, 0 < f t) (v : ContinuousOn V fieldBand) (cc : ConcaveOn ℝ fieldBand V)
    (s : Icc l r ⊆ Ioo (-1) 1) (e : l < r) (pm : 0 < m)
    (h : (∫ t in Icc l r, fieldBeta d t*(f t^2-m)*Real.exp (V t)) = 0) :
    (∫ t in Icc l r, fieldBeta d t*fieldPayoff d f m t*Real.exp (V t)) ≤ 0 := by
  have u := s.trans Ioo_subset_Icc_self
  have b := (field_beta_cont d).mono s
  have a : ContinuousOn (fieldPayoff d f m) fieldBand :=
    (field_reward_c d c p).sub (continuousOn_const.mul (c.continuousOn.pow 2))
  apply localize l r V (fun t => fieldBeta d t*(f t^2-m))
    (fun t => fieldBeta d t*fieldPayoff d f m t) e (v.mono u) (cc.subset u (convex_Icc ..))
    (b.mul (((c.continuousOn.mono u).pow 2).sub continuousOn_const)) (b.mul (a.mono u)) h
  · intro x hx height
    have j := field_beta_pos d (s hx)
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp height).resolve_left j.ne')
    apply mul_nonpos_of_nonneg_of_nonpos j.le
    have w : 0 ≤ fieldKin f x := mul_nonneg (by
      have g := s hx
      nlinarith [g.1,g.2]) (sq_nonneg _)
    unfold fieldPayoff fieldReward
    rw [eq]
    linarith
  intro a b k al ab br
  exact field_interval_test hd k c p ((Icc_subset_Icc al br).trans u) ab pm
end HeightField
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {f V F : ℝ → ℝ} {a : ℝ}
def fieldRadius (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)
lemma field_rad_lim : Tendsto fieldRadius atTop (𝓝 1) := by
  unfold fieldRadius; simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
lemma field_sub_band (a : ℝ) (h : a < 1) : Icc (-a) a ⊆ Ioo (-1) 1 :=
  fun _ x => ⟨lt_of_lt_of_le (neg_lt_neg h) x.1,x.2.trans_lt h⟩
lemma field_exhaust (i : IntegrableOn F fieldBand) :
    Tendsto (fun n => ∫ t in Icc (-(fieldRadius n)) (fieldRadius n), F t) atTop
      (𝓝 (∫ t in fieldBand, F t)) := by
  let A := fun n => Icc (-(fieldRadius n)) (fieldRadius n)
  have u := i.mono_set Ioo_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioo]
  have e (n : ℕ) : A n ⊆ Ioo (-1) 1 := field_sub_band _ (by unfold fieldRadius; simp; positivity)
  have j (n : ℕ) : (∫ t in Icc (-(fieldRadius n)) (fieldRadius n), F t) =
      ∫ t in Ioo (-1:ℝ) 1, (A n).indicator F t := by
    rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (e n)]
  simp_rw [j]
  apply tendsto_integral_of_dominated_convergence (fun x => |F x|) _ u.abs _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [field_rad_lim.eventually (lt_mem_nhds hx.2),
      field_rad_lim.neg.eventually (gt_mem_nhds hx.1)] with n hn hm
    exact (indicator_of_mem (show x ∈ A n from ⟨hm.le,hn.le⟩) F).symm
  · exact fun n => (u.indicator measurableSet_Icc).aestronglyMeasurable
  intro n
  exact ae_of_all _ fun x => by
    by_cases h : x ∈ A n <;> simp [h,Real.norm_eq_abs]
def fieldWeighted (d : ℕ) (V F : ℝ → ℝ) (t : ℝ) := fieldBeta d t * F t * Real.exp (V t)
lemma field_weight_int (hd : 0 < d) (v : ContinuousOn V fieldBand) (c : ContinuousOn F fieldBand) :
    IntegrableOn (fieldWeighted d V F) fieldBand :=
  ((field_beta_int hd).mul_continuousOn c isCompact_Icc).mul_continuousOn v.rexp isCompact_Icc
lemma field_weight_eq (hd : 0 < d) (v : ContDiffOn ℝ ∞ V fieldBand) (c : ContinuousOn F fieldBand) :
    (∫ t in fieldBand, fieldWeighted d V F t) =
      fieldVol d * fieldPartition d V * ∫ x : unitSphere d, F (height x) ∂fieldLaw d V := by
  have e := field_height_int hd (c.mul v.continuousOn.rexp)
  unfold fieldAgrees at e
  unfold fieldWeighted
  simp_rw [mul_assoc]
  rw [e,field_integrate v,← integral_const_mul (fieldPartition d V)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold fieldDensity
  have := field_zpos d v
  field_simp
lemma field_weight_sub (hd : 0 < d) (v : ContinuousOn V fieldBand) {G : ℝ → ℝ}
    (c : ContinuousOn F fieldBand) (g : ContinuousOn G fieldBand) (C : ℝ) (h : a < 1) :
    (∫ t in Icc (-a) a, fieldBeta d t*(F t-C*G t)*Real.exp (V t)) =
      (∫ t in Icc (-a) a, fieldWeighted d V F t)-C*∫ t in Icc (-a) a, fieldWeighted d V G t := by
  have s := (field_sub_band a h).trans Ioo_subset_Icc_self
  rw [← integral_const_mul,← integral_sub ((field_weight_int hd v c).mono_set s)
    (((field_weight_int hd v g).mono_set s).const_mul C)]
  apply integral_congr_ae
  filter_upwards with x
  unfold fieldWeighted
  ring
lemma field_window (hd : 0 < d) (v : ContinuousOn V fieldBand) (cc : ConcaveOn ℝ fieldBand V)
    (c : ContDiffOn ℝ ∞ f fieldBand) (p : ∀ t ∈ fieldBand, 0 < f t) (ha : 0 < a) (h : a < 1)
    {M partitionFunction : ℝ} (m : 0 < M) (height : 0 < partitionFunction)
    (em : M = ∫ t in Icc (-a) a, fieldWeighted d V (fun y => f y^2) t)
    (ez : partitionFunction = ∫ t in Icc (-a) a, fieldWeighted d V (fun _ => 1) t) :
    (∫ t in Icc (-a) a, fieldWeighted d V (fieldReward d f) t) ≤ d*Real.log (M/partitionFunction)*M := by
  have q := c.continuousOn.pow 2
  have b := field_weight_sub hd v q (continuousOn_const (c:=(1:ℝ))) (M/partitionFunction) h
  simp only [mul_one,← em,← ez,div_mul_cancel₀ _ height.ne',sub_self] at b
  have j := field_inner_test hd c p v cc (field_sub_band a h) (by linarith) (div_pos m height) b
  unfold fieldPayoff at j
  erw [field_weight_sub hd v (field_reward_c d c p) q _ h,← em] at j
  exact sub_nonpos.mp j
lemma field_law_one (d : ℕ) (v : ContDiffOn ℝ ∞ V fieldBand) :
    (∫ _ : unitSphere d, (1:ℝ) ∂fieldLaw d V) = 1 := by
  rw [field_integrate v]
  simp only [fieldDensity,mul_one,integral_div]
  exact div_self (field_zpos d v).ne'
theorem field_band_test (hd : 0 < d) (v : ContDiffOn ℝ ∞ V fieldBand) (cc : ConcaveOn ℝ fieldBand V)
    (c : ContDiffOn ℝ ∞ f fieldBand) (p : ∀ t ∈ fieldBand, 0 < f t)
    (mass : (∫ x : unitSphere d, f (height x)^2 ∂fieldLaw d V) = 1) :
    (∫ x : unitSphere d, fieldReward d f (height x) ∂fieldLaw d V) ≤ 0 := by
  have t := v.continuousOn
  have a := field_exhaust (field_weight_int hd t (field_reward_c d c p))
  have b := field_exhaust (field_weight_int hd t (c.continuousOn.pow 2))
  have j := field_exhaust (field_weight_int hd t (continuousOn_const (c:=(1:ℝ))))
  erw [field_weight_eq hd v (field_reward_c d c p)] at a
  erw [field_weight_eq hd v (c.continuousOn.pow 2),mass,mul_one] at b
  erw [field_weight_eq hd v continuousOn_const,field_law_one d v,mul_one] at j
  have q := mul_pos (field_vol_pos hd) (field_zpos d v)
  have l := b.div j q.ne'
  rw [div_self q.ne'] at l
  have g := ((l.log one_ne_zero).const_mul (d:ℝ)).mul b
  rw [Real.log_one,mul_zero,zero_mul] at g
  apply nonpos_of_mul_nonpos_right _ q
  apply le_of_tendsto_of_tendsto a g
  filter_upwards [b.eventually (lt_mem_nhds q),j.eventually (lt_mem_nhds q),
    field_rad_lim.eventually (lt_mem_nhds zero_lt_one)] with n hn hm h
  exact field_window hd t cc c p h (by unfold fieldRadius; simp; positivity) hn hm rfl rfl
end HeightField
end

section
open MeasureTheory Set
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {V f : ℝ → ℝ} {w : SobolevPair d}
lemma field_dens_c (d : ℕ) (v : ContDiffOn ℝ ∞ V fieldBand) :
    Continuous (fieldDensity V (d:=d)) :=
  (field_height_cont d v.continuousOn).rexp.div_const _
lemma field_profile_cost (hd : 0 < d) (v : ContDiffOn ℝ ∞ V fieldBand) (cc : ConcaveOn ℝ fieldBand V)
    (c : ContDiffOn ℝ ∞ f fieldBand) (p : ∀ t ∈ fieldBand, 0 < f t)
    (h : fieldUnit V w) (e : w.1 = fun x => f (height x)) :
    0 ≤ fieldCost V d w := by
  have mass := h.2
  rw [e] at mass
  have b := field_band_test hd v cc c p mass
  have g := isWeakGradient.unique h.1 (field_vec_h d c) e.eventuallyEq
  have i := integrable_mul_continuous (log_int hd h.1) (field_dens_c d v)
  have j := integrable_mul_continuous h.1.2.1.norm.integrable_sq (field_dens_c d v)
  have a : (∫ x : unitSphere d, fieldReward d f (height x) ∂fieldLaw d V) =
      (d:ℝ)*(∫ x, w.1 x^2*Real.log (w.1 x^2) ∂fieldLaw d V) -
        2*(∫ x, ‖w.2 x‖^2 ∂fieldLaw d V) := by
    simp_rw [field_integrate v]
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (i.const_mul _) (j.const_mul _)]
    apply integral_congr_ae
    filter_upwards [g] with x hx
    rw [hx,field_vec_sq,e,fieldReward]
    ring
  rw [a] at b
  rw [fieldCost,entropy,h.2,Real.log_one,mul_zero,sub_zero]
  linarith

theorem field_unit_bound (hd : 0 < d) (v : ContDiffOn ℝ ∞ V fieldBand) (cc : ConcaveOn ℝ fieldBand V)
    (s : fieldSigns (fieldPotential d d V) ∨ ((d:ℝ) = d ∧ fieldQuadratic (fieldPotential d d V)))
    (hw : fieldUnit V w) : 0 ≤ fieldCost V d w := by
  have cb := field_potential_smooth d d v
  have hr : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨⟨u,m⟩,ax⟩ := field_conjugate hd hr cb s
  obtain ⟨g,hg,e⟩ := field_reg_proved hd hr cb u m
  obtain ⟨G,mg,_⟩ := field_abs_least hd m e
  have l := field_min_back hd v mg
  obtain ⟨f,c,p,eq⟩ := field_profile hd cb hg (by
    intro x y he
    rw [pole_height,pole_height] at he
    exact field_lat hg.1.continuous e (ax u m) x y he)
  apply le_trans _ (l.2 w hw)
  apply field_profile_cost hd v cc (c.mul (field_factor_c d v)) _ l.1
  · funext x
    change restrictToSphere g x * _ = _
    rw [eq,Function.comp_apply,pole_height]
  intro t ht
  exact mul_pos (p t ht) (Real.exp_pos _)
end HeightField
end

section
open MeasureTheory Set
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {V : ℝ → ℝ} {w : SobolevPair d}
lemma field_mass_scale (s : ℝ) (V : ℝ → ℝ) (w : SobolevPair d) :
    (∫ x, (rescale s w).1 x^2 ∂fieldLaw d V) = s^2*(∫ x, w.1 x^2 ∂fieldLaw d V) := by
  simp only [rescale,mul_pow,integral_const_mul]
lemma field_cost_scale (hd : 0 < d) (v : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient w.1 w.2)
    {s : ℝ} (p : s ≠ 0) (m : (∫ x, w.1 x^2 ∂fieldLaw d V) ≠ 0) :
    fieldCost V d (rescale s w) = s^2*fieldCost V d w := by
  have i := integrable_mul_continuous (log_int hd h) (field_dens_c d v)
  have j := integrable_mul_continuous h.1.integrable_sq (field_dens_c d v)
  have e : (∫ x, (s*w.1 x)^2*Real.log ((s*w.1 x)^2) ∂fieldLaw d V) =
      s^2*((∫ x, w.1 x^2*Real.log (w.1 x^2) ∂fieldLaw d V)+
        Real.log (s^2)*(∫ x, w.1 x^2 ∂fieldLaw d V)) := by
    simp_rw [field_integrate v]
    rw [← integral_const_mul,← integral_add i (j.const_mul _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases q : w.1 x = 0
    · simp [q]
    rw [mul_pow,Real.log_mul (pow_ne_zero _ p) (pow_ne_zero _ q)]
    ring
  unfold fieldCost entropy
  rw [field_mass_scale,Real.log_mul (pow_ne_zero _ p) m]
  simp only [rescale,norm_smul,Real.norm_eq_abs]
  rw [e]
  simp_rw [mul_pow,sq_abs,integral_const_mul]
  ring

lemma field_zero_cost (v : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient w.1 w.2)
    (m : (∫ x, w.1 x^2 ∂fieldLaw d V) = 0) : 0 ≤ fieldCost V d w := by
  rw [fieldCost,entropy,m,zero_mul,sub_zero,field_integrate v (fun x => w.1 x^2*Real.log (w.1 x^2))]
  rw [field_integrate v] at m
  have a := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x =>
    mul_nonneg (div_pos (Real.exp_pos _) (field_zpos d v)).le (sq_nonneg _))
    (integrable_mul_continuous h.1.integrable_sq (field_dens_c d v))).mp m
  have j : (∫ x, fieldDensity V x*(w.1 x^2*Real.log (w.1 x^2)) ∂sigma d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [a] with x hx
    change fieldDensity V x*w.1 x^2 = 0 at hx
    rw [← mul_assoc,hx,zero_mul]
    rfl
  rw [j,mul_zero,sub_zero]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem field_concave (hd : 0 < d) {r : ℝ} (v : ContDiffOn ℝ ∞ V fieldBand)
    (s : fieldSigns (fieldPotential d r V) ∨ (r = d ∧ fieldQuadratic (fieldPotential d r V))) :
    fieldConcaveBound d r V := by
  intro e cc u h
  subst r
  let M := ∫ x, u.1 x^2 ∂fieldLaw d V
  have nn : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  rcases nn.eq_or_lt with q|q
  · exact field_zero_cost v h q.symm
  have a := (Real.sqrt_pos.mpr q).ne'
  have l : fieldUnit V (rescale (Real.sqrt M)⁻¹ u) := by
    refine ⟨h.scale _,?_⟩
    rw [field_mass_scale,inv_pow,Real.sq_sqrt nn]
    exact inv_mul_cancel₀ q.ne'
  have b := field_unit_bound hd v cc s l
  rw [field_cost_scale hd v h (inv_ne_zero a) q.ne'] at b
  exact nonneg_of_mul_nonneg_right b (sq_pos_of_ne_zero (inv_ne_zero a))

theorem wider_bound (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ ∞ V (Icc (-1) 1))
    (hB : fieldSigns (fieldPotential d r V) ∨ (r = d ∧ fieldQuadratic (fieldPotential d r V))) :
    widerConclusion d r V :=
  (field_separate d r V).mpr ⟨field_wider_axial hd hr hV hB,field_concave hd hV hB⟩
end HeightField
end

end TiltedSphere
