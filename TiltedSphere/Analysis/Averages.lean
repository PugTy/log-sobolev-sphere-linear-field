import TiltedSphere.Analysis.WeakGradient

/-! Normalize powers of spherical caps and compute their first two derivatives. Prove approximation of continuous functions and identify limits by duality. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

def cap (a : unitSphere d) (y : ambientSpace d) := (1 + ⟪y,a.val⟫) / 2

lemma cap_range (a x : unitSphere d) : cap a x.val ∈ Set.Icc (0:ℝ) 1 := by
  have b := abs_real_inner_le_norm x.val a.val
  rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp a.property] at b
  unfold cap
  constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2]

lemma cap_grad (a x : unitSphere d) (n : ℕ) (w : ambientSpace d) :
    ⟪tangentGradient (fun y => cap a y ^ n) x,w⟫ =
    n / (2:ℝ) * cap a x.val ^ (n-1) * (⟪a.val,w⟫ - ⟪x.val,a.val⟫ * ⟪x.val,w⟫) := by
  have h := ((((hasFDerivAt_id x.val).inner ℝ
    (hasFDerivAt_const a.val x.val)).const_add (1:ℝ)).mul_const (2:ℝ)⁻¹).pow n
  simp only [id_eq] at h
  unfold tangentGradient cap
  simp only [div_eq_mul_inv]
  rw [inner_sub_left, real_inner_smul_left, inner_gradient_left h.differentiableAt,
    inner_gradient_left h.differentiableAt,h.fderiv]
  simp [fderivInnerCLM_apply,real_inner_comm a.val,nsmul_eq_mul]
  ring

lemma cap_radial (a x : unitSphere d) (n : ℕ) :
    ⟪tangentGradient (fun y => cap a y ^ n) x,a.val⟫ =
    2 * n * (cap a x.val ^ n - cap a x.val ^ (n+1)) := by
  rw [cap_grad,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp a.property]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ,cap]
    ring
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

def moment (a : unitSphere d) (f : unitSphere d → ℝ) (n : ℕ) :=
  ∫ x, f x * cap a x.val ^ n ∂sigma d

lemma moment_int (a : unitSphere d) (hf : Integrable f (sigma d)) (n : ℕ) :
    Integrable (fun x => f x * cap a x.val ^ n) (sigma d) := by
  apply hf.mul_bdd (c := 1)
  · exact (show Continuous (fun x : unitSphere d => cap a x.val ^ n) by unfold cap; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (cap_range a x).1 _)]
  exact pow_le_one₀ (cap_range a x).1 (cap_range a x).2

lemma poisson_moment (a : unitSphere d) (h : weakPoisson f G r) (n : ℕ) :
    moment a r (n+1) = ((n:ℝ)+1) *
      (((n:ℝ)+d/2)*moment a f n - ((n:ℝ)+d)*moment a f (n+1)) := by
  have p := h.2.2 (fun y => cap a y ^ (n+1)) (by unfold cap; exact ((contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).div_const _).pow _)
  have g := h.1.2.2.2 a.val (fun y => cap a y ^ n) (by unfold cap; exact ((contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).div_const _).pow _)
  have hf := h.1.1.integrable (by norm_num)
  apply neg_injective
  unfold moment
  rw [← p, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((moment_int a hf n).const_mul _) ((moment_int a hf (n+1)).const_mul _), ← integral_const_mul]
  calc
    _ = ((n:ℝ)+1)/2 * (∫ x, cap a x.val ^ n * ⟪G x,a.val⟫ ∂sigma d) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [h.1.2.2.1] with x hx
      rw [real_inner_comm,cap_grad,real_inner_comm (G x),real_inner_comm (G x) x.val,
        hx,Nat.succ_sub_one,Nat.cast_succ]
      ring
    _ = _ := by
      rw [g, ← integral_const_mul, ← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [cap_radial,pow_succ]
      unfold cap
      ring

def capScale (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => capScale d n * ((n:ℝ)+d) / ((n:ℝ)+d/2)

def capAverage (f : unitSphere d → ℝ) (n : ℕ) (a : unitSphere d) := capScale d n * moment a f n

lemma cap_scale_pos (hd : 0 < d) (n : ℕ) : 0 < capScale d n := by
  induction n with
  | zero => simp [capScale]
  | succ n ih => rw [capScale]; positivity

theorem avg_step (hd : 0 < d) (h : weakPoisson f G r) (n : ℕ) (a : unitSphere d) :
    capAverage f (n+1) a - capAverage f n a = -capAverage r (n+1) a / (((n:ℝ)+1)*(n+d)) := by
  unfold capAverage
  rw [poisson_moment a h,capScale]
  have : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp
  ring

lemma cap_dom (a x : unitSphere d) (n : ℕ) : ‖f x * cap a x.val ^ n‖ ≤ ‖f x‖ := by
  rw [norm_mul,Real.norm_eq_abs (cap _ _ ^ n),abs_of_nonneg (pow_nonneg (cap_range a x).1 _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (cap_range a x).1 (cap_range a x).2)

lemma avg_cont (hf : Integrable f (sigma d)) (n : ℕ) : Continuous (capAverage f n) := by
  unfold capAverage moment
  apply continuous_const.mul
  refine continuous_of_dominated (fun a => (moment_int a hf n).aestronglyMeasurable)
    (fun a => ae_of_all _ fun x => cap_dom a x n) hf.norm ?_
  filter_upwards with x
  unfold cap
  fun_prop
end

section
open MeasureTheory Filter Topology Metric Set
set_option linter.unusedSectionVars false

variable {X Y A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {s : Set X} {x : X}

lemma locally_bounded_uniformly {F : X → A → Y} (hs : IsOpen s) (hx : x ∈ s)
    (c : ContinuousOn (Function.uncurry F) (s ×ˢ (univ : Set A))) :
    ∃ B : ℝ, ∃ t ∈ 𝓝 x, t ⊆ s ∧ ∀ y ∈ t, ∀ a, ‖F y a‖ ≤ B := by
  obtain ⟨r,p,h⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  obtain ⟨B,b⟩ := ((isCompact_closedBall x r).prod (isCompact_univ (X:=A))).exists_bound_of_continuousOn
    (c.mono (prod_mono h (Set.Subset.refl _)))
  exact ⟨B,_,closedBall_mem_nhds x p,h,fun y hy a => b (y,a) ⟨hy,mem_univ _⟩⟩

lemma continuous_slice {F : X → A → Y} (hx : x ∈ s)
    (c : ContinuousOn (Function.uncurry F) (s ×ˢ (univ : Set A))) :
    Continuous (F x) :=
  c.comp_continuous (continuous_const.prodMk continuous_id) (fun a => ⟨hx,mem_univ a⟩)

lemma has_fderiv_at_integral {F : X → A → Y} {D : X → A → X →L[ℝ] Y}
    (hs : IsOpen s) (hx : x ∈ s)
    (c : ContinuousOn (Function.uncurry F) (s ×ˢ (univ : Set A)))
    (e : ContinuousOn (Function.uncurry D) (s ×ˢ (univ : Set A)))
    (h : ∀ y ∈ s, ∀ a, HasFDerivAt (fun z => F z a) (D y a) y) :
    HasFDerivAt (fun z => ∫ a, F z a ∂μ) (∫ a, D x a ∂μ) x := by
  obtain ⟨B,t,ht,j,b⟩ := locally_bounded_uniformly hs hx e
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=D) ht
    (Eventually.mono (hs.mem_nhds hx) fun y hy => (continuous_slice hy c).aestronglyMeasurable)
    ((continuous_slice hx c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (continuous_slice hx e).aestronglyMeasurable (ae_of_all _ fun a y hy => b y hy a)
    (integrable_const B) (ae_of_all _ fun a y hy => h y (j hy) a)

lemma continuous_on_integral {F : X → A → Y} (hs : IsOpen s)
    (c : ContinuousOn (Function.uncurry F) (s ×ˢ (univ : Set A))) :
    ContinuousOn (fun z => ∫ a, F z a ∂μ) s := by
  intro x hx
  obtain ⟨B,t,ht,j,b⟩ := locally_bounded_uniformly hs hx c
  apply ContinuousAt.continuousWithinAt
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.mono (hs.mem_nhds hx) fun y hy => (continuous_slice hy c).aestronglyMeasurable)
    (Eventually.mono ht fun y hy => ae_of_all _ (b y hy)) (integrable_const _) ?_
  filter_upwards with a
  exact (c.continuousAt ((hs.prod isOpen_univ).mem_nhds
    (show (x,a) ∈ s ×ˢ univ from ⟨hx,mem_univ _⟩))).tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
end

section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

variable {d : ℕ}

def radialProjection (x : ambientSpace d) : unitSphere d := if h : x ≠ 0 then ⟨TiltedSphere.normalizeVector x,by
    simpa [Metric.mem_sphere,TiltedSphere.normalizeVector] using norm_smul_inv_norm (𝕜:=ℝ) h⟩ else pole d

lemma radial_projection_eq {x : ambientSpace d} (h : x ≠ 0) : (radialProjection x).val = TiltedSphere.normalizeVector x := by simp [radialProjection,h]

@[simp] lemma radial_projection_val (x : unitSphere d) : radialProjection x.val = x := by
  apply Subtype.ext
  rw [radial_projection_eq (TiltedSphere.val_ne_zero x)]
  simp [TiltedSphere.normalizeVector]

def radialCap (x : ambientSpace d) (y : unitSphere d) := cap (radialProjection x) y.val
def radialCapDeriv (x : ambientSpace d) (y : unitSphere d) : ambientSpace d →L[ℝ] ℝ :=
  (2:ℝ)⁻¹ • (innerSL ℝ y.val).comp (fderiv ℝ TiltedSphere.normalizeVector x)
def radialCapSecondDeriv (x : ambientSpace d) (y : unitSphere d) : ambientSpace d →L[ℝ] ambientSpace d →L[ℝ] ℝ :=
  (2:ℝ)⁻¹ • ((ContinuousLinearMap.compL ℝ (ambientSpace d) (ambientSpace d) ℝ (innerSL ℝ y.val)).comp
    (fderiv ℝ (fderiv ℝ TiltedSphere.normalizeVector) x))

lemma has_fderiv_at_radial_cap {x : ambientSpace d} (h : x ≠ 0) (y : unitSphere d) :
    HasFDerivAt (fun z => radialCap z y) (radialCapDeriv x y) x := by
  have j := (innerSL ℝ y.val).hasFDerivAt.comp x
    ((TiltedSphere.smooth_unit h).differentiableAt (by norm_num)).hasFDerivAt
  apply ((j.const_add 1).mul_const (2:ℝ)⁻¹).congr_of_eventuallyEq
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h] with z hz
  simp [radialCap,cap,radial_projection_eq (show z ≠ 0 from hz),div_eq_mul_inv]

lemma has_second_fderiv_at_radial_cap {x : ambientSpace d} (h : x ≠ 0) (y : unitSphere d) :
    HasFDerivAt (fun z => radialCapDeriv z y) (radialCapSecondDeriv x y) x :=
  (((ContinuousLinearMap.compL ℝ (ambientSpace d) (ambientSpace d) ℝ (innerSL ℝ y.val)).hasFDerivAt.comp x
    (((TiltedSphere.smooth_unit h).fderiv_right (m:=1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).const_smul (2:ℝ)⁻¹)

def puncturedSpace (d : ℕ) := {x : ambientSpace d | x ≠ 0}
lemma is_open_punctured_space (d : ℕ) : IsOpen (puncturedSpace d) := isOpen_ne_fun continuous_id continuous_const

lemma dir_cont : ContinuousOn (@radialProjection d) (puncturedSpace d) := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact ((TiltedSphere.smooth_unit hx).continuousAt.congr
    (Eventually.mono ((is_open_punctured_space d).mem_nhds hx) fun z hz => (radial_projection_eq hz).symm))

lemma continuous_on_radial_cap : ContinuousOn (Function.uncurry (@radialCap d)) (puncturedSpace d ×ˢ univ) := by
  have t := dir_cont.comp (continuous_fst.continuousOn (s:=puncturedSpace d ×ˢ (univ : Set (unitSphere d))))
    (fun z hz => hz.1)
  exact (continuousOn_const.add ((continuous_subtype_val.comp continuous_snd).continuousOn.inner
    (continuous_subtype_val.comp_continuousOn t))).div_const _

lemma continuous_on_radial_cap_deriv : ContinuousOn (Function.uncurry (@radialCapDeriv d)) (puncturedSpace d ×ˢ univ) := by
  have c : ContinuousOn (fderiv ℝ (@TiltedSphere.normalizeVector d)) (puncturedSpace d) :=
    fun x hx => ((TiltedSphere.smooth_unit hx).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  exact continuousOn_const.smul (((innerSL ℝ).continuous.comp
    (continuous_subtype_val.comp continuous_snd)).continuousOn.clm_comp
    (c.comp continuous_fst.continuousOn (fun z hz => hz.1)))

lemma continuous_on_radial_cap_second_deriv : ContinuousOn (Function.uncurry (@radialCapSecondDeriv d)) (puncturedSpace d ×ˢ univ) := by
  have c : ContinuousOn (fderiv ℝ (fderiv ℝ (@TiltedSphere.normalizeVector d))) (puncturedSpace d) :=
    fun x hx => (((TiltedSphere.smooth_unit hx).fderiv_right (m:=1) (by norm_num)).fderiv_right
      (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  exact continuousOn_const.smul (((ContinuousLinearMap.compL ℝ (ambientSpace d) (ambientSpace d) ℝ).continuous.comp
    ((innerSL ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousOn.clm_comp
    (c.comp continuous_fst.continuousOn (fun z hz => hz.1)))

lemma slope_cap {x : ambientSpace d} (h : x ≠ 0) (y : unitSphere d) :
    ‖radialCapDeriv x y‖ ≤ dist y (radialProjection x)*‖fderiv ℝ TiltedSphere.normalizeVector x‖ := by
  have m : IsLocalMax (fun z => radialCap z (radialProjection x)) x := by
    filter_upwards with z
    exact (cap_range (radialProjection z) (radialProjection x)).2.trans (by simp [radialCap,cap])
  have e : radialCapDeriv x (radialProjection x) = 0 := (has_fderiv_at_radial_cap h _).fderiv.symm.trans m.fderiv_eq_zero
  have j : radialCapDeriv x y = (2:ℝ)⁻¹ • (innerSL ℝ (y.val-(radialProjection x).val)).comp (fderiv ℝ TiltedSphere.normalizeVector x) := by
    rw [map_sub,ContinuousLinearMap.sub_comp,smul_sub]
    change radialCapDeriv x y = radialCapDeriv x y - radialCapDeriv x (radialProjection x)
    rw [e,sub_zero]
  rw [j,norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(2:ℝ)⁻¹‖ ≤ 1)).trans
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖InnerProductSpace.toDual ℝ (ambientSpace d) _‖ ≤ dist y.val (radialProjection x).val
  rw [LinearIsometryEquiv.norm_map,dist_eq_norm]

lemma cont_int {f : unitSphere d → ℝ} (hf : Continuous f) : Integrable f (sigma d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end

section
open MeasureTheory Filter Topology Set

variable {d : ℕ}

def capKernel (n : ℕ) (x : ambientSpace d) (y : unitSphere d) := radialCap x y ^ (n+2)
def capKernelDeriv (n : ℕ) (x : ambientSpace d) (y : unitSphere d) :=
  (((n:ℝ)+2) * radialCap x y ^ (n+1)) • radialCapDeriv x y
def capKernelSecondDeriv (n : ℕ) (x : ambientSpace d) (y : unitSphere d) :=
  (((n:ℝ)+2) * radialCap x y ^ (n+1)) • radialCapSecondDeriv x y +
    ((((n:ℝ)+2)*((n:ℝ)+1)*radialCap x y ^ n) • radialCapDeriv x y).smulRight (radialCapDeriv x y)

lemma has_fderiv_at_cap_kernel {x : ambientSpace d} (h : x ≠ 0) (n : ℕ) (y : unitSphere d) :
    HasFDerivAt (fun z => capKernel n z y) (capKernelDeriv n x y) x := by
  simpa only [capKernel,capKernelDeriv,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel]
    using (has_fderiv_at_radial_cap h y).pow (n+2)

lemma has_second_fderiv_at_cap_kernel {x : ambientSpace d} (h : x ≠ 0) (n : ℕ) (y : unitSphere d) :
    HasFDerivAt (fun z => capKernelDeriv n z y) (capKernelSecondDeriv n x y) x := by
  simpa only [capKernelDeriv,capKernelSecondDeriv,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    smul_smul,← mul_assoc] using
    ((((has_fderiv_at_radial_cap h y).pow (n+1)).const_mul ((n:ℝ)+2)).fun_smul (has_second_fderiv_at_radial_cap h y))

lemma continuous_on_cap_kernel (n : ℕ) : ContinuousOn (Function.uncurry (@capKernel d n)) (puncturedSpace d ×ˢ univ) :=
  continuous_on_radial_cap.pow _
lemma continuous_on_cap_kernel_deriv (n : ℕ) : ContinuousOn (Function.uncurry (@capKernelDeriv d n)) (puncturedSpace d ×ˢ univ) :=
  (continuousOn_const.mul (continuous_on_radial_cap.pow _)).smul continuous_on_radial_cap_deriv
lemma continuous_on_cap_kernel_second_deriv (n : ℕ) : ContinuousOn (Function.uncurry (@capKernelSecondDeriv d n)) (puncturedSpace d ×ˢ univ) :=
  ((continuousOn_const.mul (continuous_on_radial_cap.pow _)).smul continuous_on_radial_cap_second_deriv).add
    (((ContinuousLinearMap.smulRightL ℝ (ambientSpace d) (ambientSpace d →L[ℝ] ℝ)).continuous.comp_continuousOn
      ((continuousOn_const.mul (continuous_on_radial_cap.pow _)).smul continuous_on_radial_cap_deriv)).clm_apply continuous_on_radial_cap_deriv)

def radialAverage (r : unitSphere d → ℝ) (n : ℕ) (x : ambientSpace d) := capAverage r (n+2) (radialProjection x)
def radialAverageDeriv (r : unitSphere d → ℝ) (n : ℕ) (x : ambientSpace d) :=
  capScale d (n+2) • ∫ y, r y • capKernelDeriv n x y ∂sigma d
def radialAverageSecondDeriv (r : unitSphere d → ℝ) (n : ℕ) (x : ambientSpace d) :=
  capScale d (n+2) • ∫ y, r y • capKernelSecondDeriv n x y ∂sigma d

variable {r : unitSphere d → ℝ}

lemma has_fderiv_at_radial_average (c : Continuous r) (n : ℕ) {x : ambientSpace d} (hx : x ≠ 0) :
    HasFDerivAt (radialAverage r n) (radialAverageDeriv r n x) x := by
  have j := (c.comp (continuous_snd (X:=ambientSpace d))).continuousOn (s:=puncturedSpace d ×ˢ univ)
  exact (has_fderiv_at_integral (μ:=sigma d) (F:=fun z y => r y * capKernel n z y)
    (D:=fun z y => r y • capKernelDeriv n z y) (is_open_punctured_space d) hx (j.mul (continuous_on_cap_kernel n))
    (j.smul (continuous_on_cap_kernel_deriv n)) (fun z hz y => (has_fderiv_at_cap_kernel hz n y).const_mul _)).const_mul _

lemma has_second_fderiv_at_radial_average (c : Continuous r) (n : ℕ) {x : ambientSpace d} (hx : x ≠ 0) :
    HasFDerivAt (radialAverageDeriv r n) (radialAverageSecondDeriv r n x) x := by
  have j := (c.comp (continuous_snd (X:=ambientSpace d))).continuousOn (s:=puncturedSpace d ×ˢ univ)
  exact (has_fderiv_at_integral (μ:=sigma d) (F:=fun z y => r y • capKernelDeriv n z y)
    (D:=fun z y => r y • capKernelSecondDeriv n z y) (is_open_punctured_space d) hx (j.smul (continuous_on_cap_kernel_deriv n))
    (j.smul (continuous_on_cap_kernel_second_deriv n)) (fun z hz y => (has_second_fderiv_at_cap_kernel hz n y).const_smul (r y))).const_smul (capScale d (n+2))

lemma continuous_on_radial_average_second_deriv (c : Continuous r) (n : ℕ) : ContinuousOn (radialAverageSecondDeriv r n) (puncturedSpace d) :=
  continuousOn_const.smul (continuous_on_integral (F:=fun z y => r y • capKernelSecondDeriv n z y) (is_open_punctured_space d)
    ((c.comp continuous_snd).continuousOn.smul (continuous_on_cap_kernel_second_deriv n)))
end

section
open Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma has_deriv_at_coordinate_line (x : ambientSpace d) (i : Fin (d+1)) (t : ℝ) :
    HasDerivAt (TiltedSphere.coordinateLine x i) (axisVec i) t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (axisVec i)).const_add x)

lemma has_deriv_at_radius (x : ambientSpace d) (i : Fin (d+1)) (t : ℝ) (h : TiltedSphere.coordinateLine x i t ≠ 0) :
    HasDerivAt (fun s => ‖TiltedSphere.coordinateLine x i s‖)
      (TiltedSphere.coordinateLine x i t i / ‖TiltedSphere.coordinateLine x i t‖) t := by
  have j := (has_deriv_at_coordinate_line x i t).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
  simp only [Real.sqrt_sq (norm_nonneg _),axisVec,EuclideanSpace.inner_single_right,
    RCLike.conj_to_real] at j
  exact j.congr_deriv (by ring)

lemma radial_cap_deriv {x : ambientSpace d} (h : x ≠ 0) (y : unitSphere d) (i : Fin (d+1)) :
    radialCapDeriv x y (axisVec i) = (y.val i/‖x‖ - ⟪y.val,x⟫*x i/‖x‖^3)/2 := by
  have e : TiltedSphere.coordinateLine x i 0 = x := by simp [TiltedSphere.coordinateLine]
  have z := (has_deriv_at_radius x i 0 (e.symm ▸ h)).inv (by simpa only [e] using norm_ne_zero_iff.mpr h)
  have j := (z.smul (has_deriv_at_coordinate_line x i 0)).deriv
  have a := ((TiltedSphere.smooth_unit (show TiltedSphere.coordinateLine x i 0 ≠ 0 by rw [e]; exact h)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (has_deriv_at_coordinate_line x i 0)
  have b := a.deriv.symm.trans j
  simp only [e,Pi.inv_apply] at b
  change (2:ℝ)⁻¹ * ⟪y.val,fderiv ℝ TiltedSphere.normalizeVector x (axisVec i)⟫ = _
  rw [b]
  simp [inner_add_right,real_inner_smul_right,axisVec,EuclideanSpace.inner_single_right]
  ring

lemma radial_cap_second_deriv (x y : unitSphere d) (i : Fin (d+1)) :
    radialCapSecondDeriv x.val y (axisVec i) (axisVec i) =
      (⟪y.val,x.val⟫*(3*x.val i^2-1)-2*y.val i*x.val i)/2 := by
  let L := TiltedSphere.coordinateLine x.val i
  have e : L 0 = x.val := by simp [L,TiltedSphere.coordinateLine]
  have z : L 0 ≠ 0 := by rw [e]; exact TiltedSphere.val_ne_zero x
  have a := ((has_second_fderiv_at_radial_cap z y).comp_hasDerivAt 0 (has_deriv_at_coordinate_line x.val i 0)).clm_apply
    (hasDerivAt_const (0:ℝ) (axisVec i))
  have b := (hasDerivAt_const (0:ℝ) y.val).inner ℝ (has_deriv_at_coordinate_line x.val i 0)
  have c : HasDerivAt (fun t => L t i) 1 0 := by
    simpa [L,TiltedSphere.coordinateLine] using ((hasDerivAt_id' (0:ℝ)).const_add (x.val i))
  have r := has_deriv_at_radius x.val i 0 z
  have j := (((hasDerivAt_const (0:ℝ) (y.val i)).div r (norm_ne_zero_iff.mpr z)).sub
    ((b.mul c).div (r.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr z)))).div_const 2
  have h := a.unique (j.congr_of_eventuallyEq (by
    have cl : Continuous L := by unfold L TiltedSphere.coordinateLine; fun_prop
    filter_upwards [cl.continuousAt.eventually_ne z] with t ht
    exact radial_cap_deriv ht y i))
  simp [L,TiltedSphere.coordinateLine,axisVec,EuclideanSpace.inner_single_right] at h
  unfold axisVec
  linear_combination h

lemma coord_sum (x y : unitSphere d) : ∑ i, y.val i*x.val i = ⟪y.val,x.val⟫ := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

lemma coord_sq (x : unitSphere d) : ∑ i, x.val i^2 = 1 := by
  simp_rw [sq,coord_sum]
  simp

lemma trace_radial_cap (x y : unitSphere d) :
    ∑ i, radialCapSecondDeriv x.val y (axisVec i) (axisVec i) = -(d:ℝ)*⟪y.val,x.val⟫/2 := by
  simp_rw [radial_cap_second_deriv,mul_assoc (2:ℝ)]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,coord_sum,
    Finset.sum_sub_distrib,← Finset.mul_sum,coord_sq]
  simp
  ring

lemma square_radial_cap (x y : unitSphere d) :
    ∑ i, (radialCapDeriv x.val y (axisVec i))^2 = (1-⟪y.val,x.val⟫^2)/4 := by
  let t := ⟪y.val,x.val⟫
  have e (i : Fin (d+1)) : (radialCapDeriv x.val y (axisVec i))^2 =
      (y.val i^2 - 2*t*(y.val i*x.val i)+t^2*x.val i^2)/4 := by
    rw [radial_cap_deriv (TiltedSphere.val_ne_zero x),TiltedSphere.norm_val_eq_one]
    unfold t
    ring
  simp_rw [e]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,coord_sum,coord_sq,coord_sq]
  unfold t
  ring

lemma trace_cap_kernel (x y : unitSphere d) (n : ℕ) :
    ∑ i, capKernelSecondDeriv n x.val y (axisVec i) (axisVec i) =
    ((n:ℝ)+2)*((n+1+d/2)*cap x y.val^(n+1) - (n+1+d)*cap x y.val^(n+2)) := by
  have e (i : Fin (d+1)) :
      capKernelSecondDeriv n x.val y (axisVec i) (axisVec i) =
      ((n:ℝ)+2)*cap x y.val^(n+1)*radialCapSecondDeriv x.val y (axisVec i) (axisVec i) +
      ((n:ℝ)+2)*(n+1)*cap x y.val^n*(radialCapDeriv x.val y (axisVec i))^2 := by
    simp [capKernelSecondDeriv,radialCap]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,trace_radial_cap,square_radial_cap,
    pow_succ _ (n+1),pow_succ _ n]
  unfold cap
  ring
open MeasureTheory

lemma twice_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : unitSphere d → X →L[ℝ] X →L[ℝ] ℝ} (ct : Continuous T) (v : X) :
    (∫ y, T y ∂sigma d) v v = ∫ y, T y v v ∂sigma d := by
  rw [ContinuousLinearMap.integral_apply
    (ct.integrable_of_hasCompactSupport (μ:=sigma d) (HasCompactSupport.of_compactSpace _)),
    ContinuousLinearMap.integral_apply
      ((ct.clm_apply (continuous_const (y:=v))).integrable_of_hasCompactSupport
        (μ:=sigma d) (HasCompactSupport.of_compactSpace _))]

lemma trace_raw {f : unitSphere d → ℝ} (cf : Continuous f)
    (x : unitSphere d) (n : ℕ) :
    ∑ i, radialAverageSecondDeriv f n x.val (axisVec i) (axisVec i) = capScale d (n+2) *
    ((↑(n+1 : ℕ)+1 : ℝ) * ((↑(n+1 : ℕ)+d/2)*moment x f (n+1) -
      (↑(n+1 : ℕ)+d)*moment x f (n+2))) := by
  let T := fun y => f y • capKernelSecondDeriv n x.val y
  have ct : Continuous T := cf.smul (continuous_slice (F:=@capKernelSecondDeriv d n) (show x.val ∈ puncturedSpace d from TiltedSphere.val_ne_zero x) (continuous_on_cap_kernel_second_deriv n))
  have b (i) : Integrable (fun y => T y (axisVec i) (axisVec i)) (sigma d) :=
    cont_int ((ct.clm_apply continuous_const).clm_apply continuous_const)
  have e (i) : radialAverageSecondDeriv f n x.val (axisVec i) (axisVec i) =
      capScale d (n+2) * ∫ y, T y (axisVec i) (axisVec i) ∂sigma d := by
    change capScale d (n+2) * (∫ y, T y ∂sigma d) (axisVec i) (axisVec i) = _
    rw [twice_apply ct]
  simp_rw [e]
  rw [← Finset.mul_sum,← integral_finset_sum _ (fun i _ => b i)]
  congr 1
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((moment_int x (cont_int cf) _).const_mul _) ((moment_int x (cont_int cf) _).const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [T,ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.mul_sum,trace_cap_kernel,Nat.cast_succ]
  ring
lemma trace_radial_average {f r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d} (cf : Continuous f)
    (h : weakPoisson f G r) (x : unitSphere d) (n : ℕ) :
    ∑ i, radialAverageSecondDeriv f n x.val (axisVec i) (axisVec i) = capAverage r (n+2) x := by
  rw [trace_raw cf,capAverage,poisson_moment x h (n+1)]
end

section
open MeasureTheory Filter Topology Submodule
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma equal_mass (x z : unitSphere d) (n : ℕ) :
    moment x (fun _ => 1) n = moment z (fun _ => 1) n := by
  let R := (ℝ ∙ (x.val-z.val))ᗮ.reflection
  have e : R x.val = z.val := reflection_sub (by simp)
  have m := sigma_invariant R
  let g := fun y : unitSphere d => 1 * cap z y.val ^ n
  have c : Continuous g := by unfold g cap; fun_prop
  have a := integral_map m.measurable.aemeasurable
    (c.aestronglyMeasurable (μ:=(sigma d).map (act R)))
  rw [m.map_eq] at a
  refine Eq.trans ?_ a.symm
  apply integral_congr_ae
  filter_upwards with y
  unfold g cap
  change _ = 1*((1+⟪R y.val,z.val⟫)/2)^n
  rw [← e,R.inner_map_map]

lemma half_mass (x : unitSphere d) : moment x (fun _ => 1) 1 = 1/2 := by
  let z : unitSphere d := ⟨-x.val,by simp⟩
  have a : moment x (fun _ => 1) 1 + moment z (fun _ => 1) 1 = 1 := by
    unfold moment
    rw [← integral_add (moment_int x (integrable_const _) _) (moment_int z (integrable_const _) _)]
    calc
      _ = ∫ _ : unitSphere d, (1:ℝ) ∂sigma d := by
        apply integral_congr_ae
        filter_upwards with y
        simp [cap,z]
        ring
      _ = _ := by simp
  rw [← equal_mass x z] at a
  linarith

lemma constant_jets (n : ℕ) {x : ambientSpace d} (hx : x ≠ 0) :
    radialAverageDeriv (fun _ => 1) n x = 0 ∧ radialAverageSecondDeriv (fun _ => 1) n x = 0 := by
  let u := fun _ : unitSphere d => (1:ℝ)
  have e : radialAverage u n = fun _ => capAverage u (n+2) (radialProjection x) :=
    funext fun z => congrArg (capScale d (n+2) * ·) (equal_mass (radialProjection z) (radialProjection x) (n+2))
  have j (z : ambientSpace d) (hz : z ≠ 0) : radialAverageDeriv u n z = 0 := by
    have a := (has_fderiv_at_radial_average (r:=u) continuous_const n hz).fderiv
    rw [e,fderiv_fun_const] at a
    exact a.symm
  have b := (has_second_fderiv_at_radial_average (r:=u) continuous_const n hx).congr_of_eventuallyEq
    (show (fun _ => 0) =ᶠ[𝓝 x] radialAverageDeriv u n from
      Eventually.mono ((is_open_punctured_space d).mem_nhds hx) fun z hz => (j z hz).symm)
  have a := b.fderiv
  rw [fderiv_fun_const] at a
  exact ⟨j x hx,a.symm⟩

lemma mass_step (hd : 0 < d) (x : unitSphere d) (n : ℕ) :
    ((↑(n+1 : ℕ)+d/2):ℝ)*moment x (fun _ => 1) (n+1) =
      (↑(n+1 : ℕ)+d : ℝ)*moment x (fun _ => 1) (n+2) := by
  let u := fun _ : unitSphere d => (1:ℝ)
  have a : radialAverageSecondDeriv u n x.val = 0 := (constant_jets n (TiltedSphere.val_ne_zero x)).2
  have t := trace_raw (f:=u) continuous_const x n
  rw [a] at t
  simp only [ContinuousLinearMap.zero_apply,Finset.sum_const_zero] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left
    (cap_scale_pos hd _).ne')).resolve_left (by positivity))

lemma avg_one (hd : 0 < d) (a : unitSphere d) (n : ℕ) :
    capAverage (fun _ => 1) n a = 1 := by
  have p : 0 < (d:ℝ) := by exact_mod_cast hd
  cases n with
  | zero => simp [capAverage,capScale,moment]
  | succ n =>
    induction n with
    | zero =>
      rw [capAverage,half_mass,capScale,capScale]
      push_cast
      field_simp
      ring
    | succ n ih =>
      unfold capAverage at *
      rw [capScale]
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity),one_mul]
      linear_combination -capScale d (n+1) * mass_step hd a n +
        (↑(n+1 : ℕ)+d/2 : ℝ)*ih
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {f g : unitSphere d → ℝ}

lemma avg_mono (hd : 0 < d) (hf : Integrable f (sigma d)) (hg : Integrable g (sigma d))
    (h : ∀ x, f x ≤ g x) (n : ℕ) (a : unitSphere d) : capAverage f n a ≤ capAverage g n a :=
  mul_le_mul_of_nonneg_left (integral_mono (moment_int a hf n) (moment_int a hg n)
    (fun x => mul_le_mul_of_nonneg_right (h x) (pow_nonneg (cap_range a x).1 _)))
    (cap_scale_pos hd n).le

lemma avg_affine (hd : 0 < d) (hf : Integrable f (sigma d))
    (b c : ℝ) (n : ℕ) (a : unitSphere d) :
    capAverage (fun x => b + c*f x) n a = b + c * capAverage f n a := by
  have h := avg_one hd a n
  unfold capAverage moment at *
  simp only [one_mul] at h
  simp_rw [add_mul,mul_assoc c]
  have i := moment_int a (integrable_const (1:ℝ) (μ:=sigma d)) n
  simp only [one_mul] at i
  rw [integral_add (i.const_mul b) ((moment_int a hf n).const_mul c),
    integral_const_mul,integral_const_mul]
  linear_combination b*h

lemma cap_int (a : unitSphere d) : Integrable (fun x : unitSphere d => cap a x.val) (sigma d) :=
  (show Continuous (fun x : unitSphere d => cap a x.val) by unfold cap; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma avg_cap (hd : 0 < d) (n : ℕ) (a : unitSphere d) :
    capAverage (fun x : unitSphere d => cap a x.val) n a = ((n:ℝ)+d/2)/(n+d) := by
  have h := avg_one hd a (n+1)
  unfold capAverage moment at *
  simp only [one_mul,pow_succ',capScale] at h
  have : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp at h ⊢
  linarith

lemma cap_dist (a x : unitSphere d) : dist x a ^ 2 = 4*(1-cap a x.val) := by
  change dist x.val a.val ^ 2 = _
  rw [dist_eq_norm,norm_sub_sq_real,mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp a.property]
  unfold cap
  ring

lemma cap_approx (hd : 0 < d) (hf : Continuous f) :
    TendstoUniformly (capAverage f) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨δ,p,m⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let B := 8*|C|/δ^2
  have bp : 0 ≤ B := by unfold B; positivity
  have t : Tendsto (fun n : ℕ => B*d/2 / ((n:ℝ)+d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn a
  have bound (x : unitSphere d) : |f x - f a| ≤ ε/2+B*(1-cap a x.val) := by
    by_cases h : dist x a < δ
    · rw [← Real.dist_eq]
      exact (m h).le.trans (le_add_of_nonneg_right (mul_nonneg bp (sub_nonneg.mpr (cap_range a x).2)))
    have l : δ^2 ≤ 4*(1-cap a x.val) := (pow_le_pow_left₀ p.le (le_of_not_gt h) 2).trans_eq (cap_dist a x)
    have j : 2*|C| ≤ B*(1-cap a x.val) := by
      unfold B
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left l (abs_nonneg C)]
    have r := b x (Set.mem_univ _)
    have s := b a (Set.mem_univ _)
    rw [Real.norm_eq_abs] at r s
    linarith [abs_sub (f x) (f a),le_abs_self C]
  have u := avg_mono hd (cont_int hf)
    ((integrable_const (f a+ε/2+B)).add ((cap_int a).const_mul (-B)))
    (fun x => by dsimp; linarith [(abs_le.mp (bound x)).2]) n a
  have v := avg_mono hd
    ((integrable_const (f a-ε/2-B)).add ((cap_int a).const_mul B)) (cont_int hf)
    (fun x => by dsimp; linarith [(abs_le.mp (bound x)).1]) n a
  simp only [Pi.add_def] at u v
  rw [avg_affine hd (cap_int a),avg_cap hd] at u v
  have e : B*(((n:ℝ)+d/2)/(n+d)) = B-B*d/2/(n+d) := by
    have : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
    ring
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end

section
open Filter Topology
theorem uniform_of_steps {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {b : ℕ → ℝ}
    (c : ∀ n, Continuous (u n)) (s : Summable b)
    (h : ∀ n x, ‖u (n+1) x - u n x‖ ≤ b n) :
    ∃ g, Continuous g ∧ TendstoUniformly u g atTop := by
  let v := fun n x => u (n+1) x - u n x
  refine ⟨fun x => (∑' n, v n x) + u 0 x,
    (continuous_tsum (f:=v) (fun n => (c _).sub (c _)) s h).add (c 0),?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_tsum_nat (f:=v) s h) ε he] with N hN x
  specialize hN x
  unfold v at *
  rw [Finset.sum_range_sub (fun n => u n x)] at hN
  simp only [Real.dist_eq] at *
  convert hN using 2
  ring
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Manifold

variable {d : ℕ} {f g : unitSphere d → ℝ}

lemma avg_swap (hf : Integrable f (sigma d)) (hg : Integrable g (sigma d)) (n : ℕ) :
    (∫ x, g x * capAverage f n x ∂sigma d) = ∫ y, f y * capAverage g n y ∂sigma d := by
  let F := fun x y => g x * f y * cap (d:=d) x y.val ^ n
  have i : Integrable (Function.uncurry F) ((sigma d).prod (sigma d)) := by
    apply (hg.mul_prod hf).mul_bdd (c:=1) (g:=fun z => cap z.1 z.2.val ^ n)
    · exact (show Continuous (fun z : unitSphere d × unitSphere d => cap z.1 z.2.val ^ n) by
        unfold cap; fun_prop).aestronglyMeasurable
    filter_upwards with z
    simpa using cap_dom (f:=fun _ => 1) z.1 z.2 n
  have j := congrArg (fun t => capScale d n * t) (integral_integral_swap (f:=F) i)
  simp only [← integral_const_mul,F] at j
  unfold capAverage moment
  simp only [← integral_const_mul]
  refine Eq.trans ?_ (j.trans ?_) <;> apply integral_congr_ae <;> filter_upwards with x <;>
    apply integral_congr_ae <;> filter_upwards with y
  · ring
  · unfold cap
    rw [real_inner_comm]
    ring

lemma test_limit {u : ℕ → unitSphere d → ℝ} (hf : Integrable f (sigma d)) (hg : Continuous g)
    (hc : ∀ n, Continuous (u n)) (ht : TendstoUniformly u g atTop) :
    Tendsto (fun n => ∫ x, f x * u n x ∂sigma d) atTop (𝓝 (∫ x, f x * g x ∂sigma d)) := by
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * (C+1))
    (Eventually.of_forall fun n => hf.aestronglyMeasurable.mul (hc n).aestronglyMeasurable)
    ?_ (hf.norm.mul_const _) (ae_of_all _ fun x => tendsto_const_nhds.mul (ht.tendsto_at x))
  filter_upwards [Metric.tendstoUniformly_iff.mp ht 1 one_pos] with n hn
  filter_upwards with x
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have j := norm_sub_norm_le (u n x) (g x)
  rw [← dist_eq_norm,dist_comm] at j
  linarith [hn x,b x (Set.mem_univ _)]

theorem avg_identify (hd : 0 < d) (hf : Integrable f (sigma d))
    (hg : Continuous g) (ht : TendstoUniformly (capAverage f) g atTop) : f =ᵐ[sigma d] g := by
  apply ae_eq_of_integral_contMDiff_smul_eq (𝓡 d) hf.locallyIntegrable (cont_int hg).locallyIntegrable
  intro φ c _
  have i := cont_int c.continuous
  have l := test_limit hf c.continuous (avg_cont i) (cap_approx hd c.continuous)
  simp_rw [← avg_swap hf i] at l
  simp only [smul_eq_mul]
  simp_rw [mul_comm (φ _) (f _)]
  exact tendsto_nhds_unique l (test_limit i hg (avg_cont hf) ht)
end

end TiltedSphere
