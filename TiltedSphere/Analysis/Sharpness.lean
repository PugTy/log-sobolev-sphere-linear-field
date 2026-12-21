import TiltedSphere.Symmetry.EndpointRegularity

/-! Evaluate the functional on exponential modes and prove equality for both families. Bound the optimal constant using the nonconstant mode or a small linear perturbation at zero field. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

def exponentialMode (b t : ℝ) (y : ambientSpace d) := b * Real.exp (t*y 0)

lemma cont_diff_wave (b t : ℝ) : ContDiff ℝ ∞ (exponentialMode (d:=d) b t) := by unfold exponentialMode; fun_prop

lemma wave_grad (b t : ℝ) (x : unitSphere d) :
    tangentGradient (exponentialMode b t) x = (t * exponentialMode b t x.val) • ((pole d).val - height x • x.val) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have p := (((L.hasFDerivAt (x := x.val)).const_mul t).exp).const_mul b
  have g : gradient (exponentialMode b t) x.val = (t * exponentialMode b t x.val) • (pole d).val := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left ((cont_diff_wave b t).differentiable (by simp) _),real_inner_smul_left]
    change fderiv ℝ (fun y => b * Real.exp (t * L y)) x.val w = _
    rw [p.fderiv]
    simp [pole,exponentialMode,L,EuclideanSpace.inner_single_left]
    ring
  unfold tangentGradient
  rw [g,real_inner_smul_left,smul_sub,smul_smul]
  simp [pole,height,EuclideanSpace.inner_single_left]

lemma wave_norm (b t : ℝ) (x : unitSphere d) :
    ‖tangentGradient (exponentialMode b t) x‖ ^ 2 = t^2 * exponentialMode b t x.val ^ 2 * (1-height x^2) := by
  rw [wave_grad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow |height x|,sq_abs]
  simp [pole,height,EuclideanSpace.inner_single_left]
  ring

lemma flip_height_coordinate (d : ℕ) (k : ℝ) : partitionFunction d (-k) = partitionFunction d k := by
  simpa [partitionFunction,height] using spin_mean (LinearIsometryEquiv.neg ℝ (E := ambientSpace d))
    (fun y => Real.exp (k*y 0)) (by fun_prop)

lemma tilt_balance (d : ℕ) (s : ℝ) :
    (∫ x, Real.exp (s*height x) * (s*(1-height x^2) - d*height x) ∂sigma d) = 0 := by
  have p := sphere_ibp (pole d).val (cont_diff_wave 1 s) (contDiff_const (c := (1:ℝ)))
  have g : ∀ x : unitSphere d, tangentGradient (fun _ => (1:ℝ)) x = 0 := by
    intro x
    simp [tangentGradient,gradient]
  simp only [g,inner_zero_left,sub_zero,mul_one,one_mul,wave_grad] at p
  have a : Continuous (fun x : unitSphere d => height x) := by unfold height; fun_prop
  have b := weight_cont d s
  have e := sub_eq_zero.mpr p
  rw [← integral_sub] at e
  · refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards with x
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left]
    simp [exponentialMode,height,pole,EuclideanSpace.inner_single_right]
    ring
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    simp only [exponentialMode,height]
    fun_prop
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma wave_sq (b s : ℝ) (x : unitSphere d) :
    exponentialMode b (s/2) x.val ^ 2 = b^2 * Real.exp (s*height x) := by
  unfold exponentialMode height
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  ring_nf

lemma wave_mass (b s : ℝ)
    (n : (∫ x : unitSphere d, exponentialMode b (s/2) x.val ^ 2 ∂sigma d) = 1) (x : unitSphere d) :
    Real.log (exponentialMode b (s/2) x.val ^ 2) = s*height x - Real.log (partitionFunction d s) := by
  simp_rw [wave_sq] at n
  rw [integral_const_mul] at n
  have a : b^2 = (partitionFunction d s)⁻¹ := eq_inv_of_mul_eq_one_left n
  rw [wave_sq,a,inv_mul_eq_div,Real.log_div (Real.exp_pos _).ne' (partition_function_pos _ _).ne',Real.log_exp]

lemma wave_value (b s : ℝ)
    (n : (∫ x : unitSphere d, exponentialMode b (s/2) x.val ^ 2 ∂sigma d) = 1) :
    functional (d:=d) s (TiltedSphere.restrictToSphere (exponentialMode b (s/2)), tangentGradient (exponentialMode b (s/2))) = minimumValue d s := by
  let f := fun x : unitSphere d => exponentialMode b (s/2) x.val
  have c : Continuous f := (cont_diff_wave b (s/2)).continuous.comp continuous_subtype_val
  have zc : Continuous (height (d:=d)) := by unfold height; fun_prop
  have l : Continuous (fun x => Real.log (f x ^ 2)) := by
    simp only [f,wave_mass b s n]
    fun_prop
  have e := (continuous_tangent_gradient (d:=d) (cont_diff_wave b (s/2))).norm.pow 2
  have i := cont_int ((c.pow 2).mul l)
  have j := cont_int ((zc.pow 2).mul (c.pow 2))
  have p := cont_int ((weight_cont d s).mul
    (show Continuous (fun x : unitSphere d => s*(1-height x^2) - d*height x) by fun_prop))
  unfold functional dirichletEnergy perturbation
  simp only [TiltedSphere.restrictToSphere]
  calc
    _ = minimumValue d s * (∫ x : unitSphere d, f x ^ 2 ∂sigma d) + (s*b^2/2) *
        ∫ x, Real.exp (s*height x) * (s*(1-height x^2) - d*height x) ∂sigma d := by
      rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_sub (i.const_mul _) (j.const_mul _),
        ← integral_add (cont_int e) ?_,
        ← integral_add ((cont_int (c.pow 2)).const_mul _) (p.const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [f,wave_norm,wave_mass b s n]; simp only [wave_sq,minimumValue]
      ring
      exact (i.const_mul (-(d:ℝ)/2)).sub (j.const_mul (s^2/4))
    _ = _ := by unfold f; rw [n,tilt_balance]; ring

theorem evaluate_modes (d : ℕ) (k : ℝ) : modeEvaluation d k := by
  rintro v ⟨h,n⟩ ⟨b,s,o,m⟩
  have a : v.1 =ᵐ[sigma d] TiltedSphere.restrictToSphere (exponentialMode b (s/2)) := by
    filter_upwards [m] with x hx
    rw [hx]
    unfold TiltedSphere.restrictToSphere exponentialMode height
    ring_nf
  have g := isWeakGradient.unique h (smooth_weak_gradient d _ (cont_diff_wave b (s/2))) a
  have e : (∫ x, v.1 x ^ 2 ∂sigma d) = ∫ x : unitSphere d, exponentialMode b (s/2) x.val ^ 2 ∂sigma d :=
    integral_congr_ae (by filter_upwards [a] with x hx; rw [hx]; rfl)
  have w := wave_value b s (e.symm.trans n)
  have p : k^2 = s^2 := by rcases o with rfl|u <;> simp [*]
  have q : partitionFunction d k = partitionFunction d s := by rcases o with rfl|u <;> simp [*,flip_height_coordinate]
  unfold functional dirichletEnergy perturbation minimumValue at w ⊢
  rw [p,q,← w]
  congr 1
  · exact integral_congr_ae (by filter_upwards [g] with x hx; rw [hx])
  · congr 2 <;> apply integral_congr_ae <;> filter_upwards [a] with x hx <;> rw [hx]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma line_density (b k t : ℝ) (x : unitSphere d) :
    Real.exp (k*height x)/partitionFunction d k * exponentialMode b t x.val ^ 2 =
      b^2/partitionFunction d k * Real.exp ((k+2*t)*height x) := by
  unfold exponentialMode height
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  rw [show (k+2*t)*x.val 0 = k*x.val 0+(t*x.val 0+t*x.val 0) by ring,Real.exp_add (k*x.val 0)]
  ring

lemma line_mass (d : ℕ) (b k t : ℝ) (o : t = 0 ∨ t = -k) :
    (∫ x : unitSphere d, exponentialMode b t x.val ^ 2 ∂tiltedLaw d k) = b^2 := by
  rw [integral_tilted_law]
  simp_rw [line_density]
  rw [integral_const_mul]
  change b^2/partitionFunction d k * partitionFunction d (k+2*t) = _
  have e : partitionFunction d (k+2*t) = partitionFunction d k := by
    rcases o with rfl|rfl
    · simp
    rw [show k+2*(-k) = -k by ring,flip_height_coordinate]
  rw [e,div_mul_cancel₀ _ (partition_function_pos _ _).ne']

lemma line_ent (d : ℕ) (b k t : ℝ) (o : t = 0 ∨ t = -k) :
    entropy (tiltedLaw d k) (fun x => exponentialMode b t x.val ^ 2) =
    ∫ x, b^2/partitionFunction d k * Real.exp ((k+2*t)*height x) * (2*t*height x) ∂sigma d := by
  have a := continuous_const (y := b^2/partitionFunction d k) |>.mul (weight_cont d (k+2*t))
  have c : Continuous (height (d:=d)) := by unfold height; fun_prop
  have j := cont_int (a.mul ((continuous_const (y:=2*t)).mul c))
  have i := (cont_int a).mul_const (Real.log (b^2))
  have m := line_mass d b k t o
  rw [integral_tilted_law] at m
  simp_rw [line_density] at m
  unfold entropy
  rw [line_mass d b k t o,sub_eq_iff_eq_add,integral_tilted_law]
  conv_rhs => rhs; lhs; rw [← m]
  rw [← integral_mul_const,← integral_add j i]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,line_density]
  by_cases h : b = 0
  · simp [h]
  rw [show exponentialMode b t x.val ^ 2 = b^2 * Real.exp (2*t*height x) by
        unfold exponentialMode height; rw [mul_pow,sq (Real.exp _),← Real.exp_add]; ring_nf,
      Real.log_mul (pow_ne_zero _ h) (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma line_gap (d : ℕ) (b k t : ℝ) (o : t = 0 ∨ t = -k) :
    smoothGap (d:=d) k d (exponentialMode b t) = 0 := by
  unfold smoothGap
  rw [line_ent d b k t o,integral_tilted_law]
  have i := cont_int ((weight_cont d k).div_const (partitionFunction d k) |>.mul
    (((continuous_tangent_gradient (d:=d) (cont_diff_wave b t)).norm.pow 2)))
  have c : Continuous (height (d:=d)) := by unfold height; fun_prop
  have j := cont_int ((continuous_const (y := b^2/partitionFunction d k) |>.mul (weight_cont d (k+2*t))).mul ((continuous_const (y:=2*t)).mul c))
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (i.const_mul _) (j.const_mul _)]
  refine Eq.trans ?_ (show 2*t*(b^2/partitionFunction d k) * _ = 0 from
    mul_eq_zero_of_right _ (tilt_balance d (k+2*t)))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_norm,show t^2 * exponentialMode b t x.val ^ 2 * (1-height x^2) =
    exponentialMode b t x.val ^ 2 * (t^2 * (1-height x^2)) by ring,← mul_assoc (Real.exp _ / _),line_density]
  rcases o with rfl|rfl <;> ring

theorem evaluate_extremals (d : ℕ) (k : ℝ) : extremalEvaluation d k := by
  rintro f G h ⟨b,e⟩
  obtain ⟨t,o,a⟩ : ∃ t, (t = 0 ∨ t = -k) ∧ f =ᵐ[sigma d] TiltedSphere.restrictToSphere (exponentialMode b t) := by
    rcases e with u|u
    · exact ⟨0,Or.inl rfl,by simpa [TiltedSphere.restrictToSphere,exponentialMode,Filter.EventuallyEq] using u⟩
    exact ⟨-k,Or.inr rfl,u⟩
  have g := isWeakGradient.unique h (smooth_weak_gradient d _ (cont_diff_wave b t)) a
  have m : tiltedLaw d k ≪ sigma d := withDensity_absolutelyContinuous _ _
  have l := line_gap d b k t o
  unfold weakGap
  unfold smoothGap at l
  refine Eq.trans ?_ l
  have p := m.ae_le
  unfold entropy
  congr 2
  · apply integral_congr_ae
    filter_upwards [p g] with x hx
    rw [hx]
  · have u := p a
    have j : (∫ x, f x ^ 2 ∂tiltedLaw d k) = ∫ x : unitSphere d, exponentialMode b t x.val ^ 2 ∂tiltedLaw d k :=
      integral_congr_ae (by filter_upwards [u] with x hx; rw [hx]; rfl)
    rw [j]
    congr 1
    apply integral_congr_ae
    filter_upwards [u] with x hx
    rw [hx]; rfl
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma transverse_integral_pos (hd : 0 < d) (k : ℝ) :
    0 < ∫ x, Real.exp (k*height x) * (1-height x^2) ∂sigma d := by
  let y : unitSphere d := ⟨EuclideanSpace.single ⟨1,by omega⟩ 1,by simp⟩
  have e : height y = 0 := by
    have j : (0 : Fin (d+1)) ≠ ⟨1,by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
    simp [y,height,EuclideanSpace.single_apply,j]
  have c : Continuous (fun x : unitSphere d => Real.exp (k*height x) * (1-height x^2)) := by unfold height; fun_prop
  refine integral_pos_of_integrable_nonneg_nonzero c (cont_int c) (fun x => ?_) (x:=y) (by simp [e])
  have b := abs_real_inner_le_norm (pole d).val x.val
  have u : |height x| ≤ 1 := by simpa [pole,height,EuclideanSpace.inner_single_left] using b
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by nlinarith [sq_abs (height x),abs_nonneg (height x)]))

lemma height_zero (d : ℕ) : (∫ x, height x ∂sigma d) = 0 := by
  have e := spin_mean (LinearIsometryEquiv.neg ℝ (E:=ambientSpace d)) (fun y => y 0) (by fun_prop)
  have a : -(∫ x, height x ∂sigma d) = ∫ x, height x ∂sigma d := by
    simpa [height,integral_neg] using e
  linarith

def heightSecondMoment (d : ℕ) := ∫ x, height x^2 ∂sigma d
def linearTest (t : ℝ) (y : ambientSpace d) := 1+t*y 0

lemma lin_grad (t : ℝ) (x : unitSphere d) :
    tangentGradient (linearTest t) x = t • ((pole d).val - height x • x.val) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have p := ((L.hasFDerivAt (x := x.val)).const_mul t).const_add (1:ℝ)
  have g : gradient (linearTest t) x.val = t • (pole d).val := by
    apply ext_inner_right ℝ
    intro w
    change ⟪gradient (fun y => 1+t*L y) x.val,w⟫ = _
    rw [inner_gradient_left p.differentiableAt,real_inner_smul_left,p.fderiv]
    simp [pole,L,EuclideanSpace.inner_single_left]
  unfold tangentGradient
  rw [g,real_inner_smul_left,smul_sub,smul_smul]
  simp [pole,height,EuclideanSpace.inner_single_left]

lemma transverse_mean (d : ℕ) :
    (∫ x, 1-height x^2 ∂sigma d) = d * heightSecondMoment d := by
  have p := sphere_ibp (pole d).val (show ContDiff ℝ ∞ (linearTest (d:=d) 1) by unfold linearTest; fun_prop)
    (contDiff_const (c := (1:ℝ)))
  have g : ∀ x : unitSphere d, tangentGradient (fun _ => (1:ℝ)) x = 0 := by intro x; simp [tangentGradient,gradient]
  simp only [g,inner_zero_left,sub_zero,mul_one,one_mul,lin_grad,one_smul] at p
  have c : Continuous (height (d:=d)) := by unfold height; fun_prop
  calc
    _ = _ := Eq.trans (integral_congr_ae (by
      filter_upwards with x
      simp [inner_sub_left,height,pole,EuclideanSpace.inner_single_right,sq])) p
    _ = (d:ℝ) * (∫ x, height x + height x^2 ∂sigma d) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp [linearTest,height,pole,EuclideanSpace.inner_single_right]
      ring
    _ = _ := by rw [integral_add (cont_int c) (cont_int (c.pow 2)),height_zero,zero_add]; rfl

lemma uniform_int (f : unitSphere d → ℝ) : (∫ x, f x ∂tiltedLaw d 0) = ∫ x, f x ∂sigma d := by
  rw [integral_tilted_law]
  simp [partitionFunction]

lemma lin_energy (d : ℕ) (t : ℝ) :
    (∫ x, ‖tangentGradient (linearTest t) x‖^2 ∂tiltedLaw d 0) = t^2*(d * heightSecondMoment d) := by
  rw [uniform_int,← transverse_mean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [lin_grad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow |height x|,sq_abs]
  simp [pole,height,EuclideanSpace.inner_single_left]
  ring_nf; simp
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma second_bound (d : ℕ) : |heightSecondMoment d| ≤ 1 := by
  have p : ∀ᵐ x ∂sigma d, ‖height x^2‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_height_le_one x)
  simpa [heightSecondMoment,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const p

lemma quad_mean (d : ℕ) (a b c : ℝ) :
    (∫ x, a + (b*height x+c*height x^2) ∂sigma d) = a+c*heightSecondMoment d := by
  have zc : Continuous (height (d:=d)) := by unfold height; fun_prop
  have i := (cont_int zc).const_mul b
  have j := (cont_int (zc.pow 2)).const_mul c
  rw [integral_add (integrable_const _) (by exact i.add j),integral_add i j,
      integral_const_mul,integral_const_mul,height_zero]
  simp [heightSecondMoment]

lemma raw_mean (d : ℕ) {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) :
    |(∫ x : unitSphere d, linearTest t x.val ^ 2 * Real.log (linearTest t x.val ^ 2) ∂sigma d) -
      3*t^2*heightSecondMoment d| ≤ 13*t^3 := by
  let F := fun x : unitSphere d => linearTest t x.val ^ 2 * Real.log (linearTest t x.val ^ 2)
  let P := fun x : unitSphere d => 0 + (2*t*height x+3*t^2*height x^2)
  have f : Continuous F := Real.continuous_mul_log.comp
    (show Continuous (fun x : unitSphere d => linearTest t x.val ^ 2) by unfold linearTest; fun_prop)
  have p : Continuous P := by unfold P height; fun_prop
  have j : ∀ᵐ x ∂sigma d, ‖F x-P x‖ ≤ 13*t^3 := by
    filter_upwards with x
    have e : |t*height x| ≤ t := by rw [abs_mul,abs_of_nonneg a]; exact mul_le_of_le_one_right a (abs_height_le_one x)
    rw [Real.norm_eq_abs,show P x = 2*(t*height x)+3*(t*height x)^2 by unfold P; ring]
    exact (raw_bound (e.trans b)).trans (by gcongr)
  have r := norm_integral_le_of_norm_le_const j
  rw [integral_sub (cont_int f) (cont_int p)] at r
  have pm : (∫ x, P x ∂sigma d) = 0+3*t^2*heightSecondMoment d := quad_mean d 0 (2*t) (3*t^2)
  rw [pm] at r
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,F,zero_add] using r

lemma ent_error (d : ℕ) {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) :
    |entropy (tiltedLaw d 0) (fun x => linearTest t x.val ^ 2) - t^2*(2*heightSecondMoment d)| ≤ 18*t^3 := by
  have m : (∫ x : unitSphere d, linearTest t x.val ^ 2 ∂sigma d) = 1+t^2*heightSecondMoment d := by
    refine Eq.trans ?_ (quad_mean d 1 (2*t) (t^2))
    apply integral_congr_ae
    filter_upwards with x
    unfold linearTest height
    ring
  unfold entropy
  rw [uniform_int,uniform_int,m]
  have i := abs_le.mp (raw_mean d a b)
  have j := abs_le.mp (mass_bound a b (second_bound d))
  unfold surplus at j
  apply abs_le.mpr
  constructor <;> linarith
end

section
open MeasureTheory Filter Topology

variable {d : ℕ}

lemma zero_limit (d : ℕ) :
    Tendsto (fun i => testScale 0 i * entropy (tiltedLaw d 0)
      (fun x => sharpnessTest d 0 i x.val ^ 2)) atTop (𝓝 (2*heightSecondMoment d)) := by
  have t : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => 18*(1/((n:ℝ)+1))) atTop (𝓝 0) by simpa using t.const_mul 18)
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
  let r := (i:ℝ)+1
  have p : 0 < r := by unfold r; positivity
  have e : sharpnessTest d 0 i = linearTest (1/r) := by
    ext y
    simp [sharpnessTest,linearTest,r,div_eq_mul_inv,mul_comm]
  have h := mul_le_mul_of_nonneg_left (ent_error d (by positivity : 0 ≤ 1/r) hi.le) (sq_nonneg r)
  rw [← abs_of_nonneg (sq_nonneg r),← abs_mul] at h
  simp only [e,testScale,if_true,Real.norm_eq_abs]
  convert h using 1
  · congr 1
    change r^2 * _ - _ = _
    field_simp
  · change 18*(1/r) = _
    rw [abs_of_nonneg (sq_nonneg r)]
    field_simp

lemma zero_tests (hd : 0 < d) : sharpnessTests d 0 := by
  have j := transverse_integral_pos hd 0
  simp only [zero_mul,Real.exp_zero,one_mul,transverse_mean] at j
  have p := pos_of_mul_pos_right j (Nat.cast_nonneg _)
  refine ⟨2*heightSecondMoment d,by positivity,zero_limit d,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have e : sharpnessTest d 0 i = linearTest (1/((i:ℝ)+1)) := by
    ext y
    simp [sharpnessTest,linearTest,div_eq_mul_inv,mul_comm]
  simp only [e,testScale,if_true,lin_energy]
  field_simp

lemma field_tests (hd : 0 < d) {k : ℝ} (hk : k ≠ 0) : sharpnessTests d k := by
  let f := exponentialMode (d:=d) 1 (-k)
  have e : ∀ i, sharpnessTest d k i = f := by intro i; ext y; simp [sharpnessTest,hk,f,exponentialMode]
  have g : (∫ x, ‖tangentGradient f x‖^2 ∂tiltedLaw d k) =
      (k^2/partitionFunction d k) * ∫ x, Real.exp (-k*height x) * (1-height x^2) ∂sigma d := by
    rw [integral_tilted_law,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [wave_norm,show (-k)^2 * exponentialMode 1 (-k) x.val ^ 2 * (1-height x^2) =
      exponentialMode 1 (-k) x.val ^ 2 * (k^2 * (1-height x^2)) by ring,← mul_assoc,line_density,
      show k+2*(-k) = -k by ring]
    ring
  have j := line_gap d 1 k (-k) (.inr rfl)
  unfold smoothGap at j
  have l := sub_eq_zero.mp j
  have a : 0 < (d:ℝ)*entropy (tiltedLaw d k) (fun x => f x.val ^ 2) := by
    unfold f
    rw [← l,g]
    exact mul_pos (by norm_num) (mul_pos (div_pos (sq_pos_of_ne_zero hk) (partition_function_pos _ _)) (transverse_integral_pos hd _))
  refine ⟨_,pos_of_mul_pos_right a (Nat.cast_nonneg _),?_,?_⟩
  · simp only [e,testScale,if_neg hk,one_mul]
    exact tendsto_const_nhds
  simp only [e,testScale,if_neg hk,one_mul]
  rw [← l]
  exact tendsto_const_nhds

theorem sharpness_tests (hd : 0 < d) (k : ℝ) : sharpnessTests d k := by
  by_cases h : k = 0
  · subst k; exact zero_tests hd
  exact field_tests hd h
end

end TiltedSphere
