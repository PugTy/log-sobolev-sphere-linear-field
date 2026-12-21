import TiltedSphere.Symmetry.Profile

/-! Normalize the exponential density and establish invariance of uniform area under isometries. Relate smooth tests to sharpness and convert the profile equation to logarithmic form. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ} {k : ℝ}
def sharpnessTest (d : ℕ) (k : ℝ) (i : ℕ) (x : ambientSpace d) :=
  if k = 0 then 1 + x 0 / ((i:ℝ)+1) else Real.exp (-k*x 0)
def testScale (k : ℝ) (i : ℕ) := if k = 0 then ((i:ℝ)+1)^2 else 1

def sharpnessTests (d : ℕ) (k : ℝ) :=
  ∃ A : ℝ, 0 < A ∧
  Tendsto (fun i => testScale k i * entropy (tiltedLaw d k)
    (fun x => sharpnessTest d k i x.val ^ 2)) atTop (𝓝 A) ∧
  Tendsto (fun i => testScale k i * (2 * ∫ x, ‖tangentGradient (sharpnessTest d k i) x‖ ^ 2 ∂tiltedLaw d k))
    atTop (𝓝 (d*A))
theorem valid_le_dimension (h : sharpnessTests d k) {r : ℝ} (v : isSmoothValid d k r) : r ≤ d := by
  obtain ⟨A,p,e,g⟩ := h
  apply le_of_mul_le_mul_right _ p
  apply le_of_tendsto_of_tendsto' (e.const_mul r) g
  intro i
  have sm : ContDiff ℝ ∞ (sharpnessTest d k i) := by
    unfold sharpnessTest
    split_ifs <;> fun_prop
  have H := v _ sm
  unfold smoothGap at H
  have hs : 0 ≤ testScale k i := by unfold testScale; split_ifs <;> positivity
  linarith only [mul_nonneg hs H]
end

section
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}
noncomputable def pole (d : ℕ) : unitSphere d :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
instance (d : ℕ) : (sigma d).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
instance (d : ℕ) : IsProbabilityMeasure (sigma d) := by
  let m := (volume : Measure (ambientSpace d)).toSphere
  haveI : Nonempty (unitSphere d) := ⟨pole d⟩
  have hm : m univ ≠ 0 := (isOpen_univ.measure_ne_zero m Set.univ_nonempty)
  constructor
  change ((m univ)⁻¹ • m) univ = 1
  exact (Measure.smul_apply _ _ _).trans (ENNReal.inv_mul_cancel hm (measure_ne_top m _))

lemma weight_cont (d : ℕ) (k : ℝ) : Continuous (fun x : unitSphere d => Real.exp (k*height x)) := by
  unfold height
  fun_prop
theorem partition_function_pos (d : ℕ) (k : ℝ) : 0 < partitionFunction d k :=
  integral_pos_of_integrable_nonneg_nonzero (weight_cont d k)
    ((weight_cont d k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => (Real.exp_pos _).le) (x := pole d) (Real.exp_pos _).ne'

lemma integral_tilted_law (k : ℝ) (g : unitSphere d → ℝ) : (∫ x, g x ∂tiltedLaw d k) =
    ∫ x, Real.exp (k*height x)/partitionFunction d k * g x ∂sigma d := by
  unfold tiltedLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    ((weight_cont d k).div_const _).measurable.ennreal_ofReal (by exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (partition_function_pos _ _).le),smul_eq_mul]
end

section
open Set MeasureTheory
open scoped Pointwise

variable {d : ℕ}
def act (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (x : unitSphere d) : unitSphere d :=
  ⟨R x.val,mem_sphere_zero_iff_norm.mpr (by simp)⟩
lemma act_cont (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) : Continuous (act R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

theorem sigma_invariant (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) :
    MeasurePreserving (act R) (sigma d) (sigma d) := by
  have m := (act_cont R).measurable
  refine ⟨m,?_⟩
  ext s hs
  rw [Measure.map_apply m hs]
  unfold sigma
  simp only [Measure.smul_apply,Measure.toSphere_apply' volume hs,Measure.toSphere_apply' volume (m hs)]
  have eq : Ioo (0:ℝ) 1 • (Subtype.val '' (act R ⁻¹' s)) =
      R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨act R y,hy,rfl⟩,(map_smul R t y.val).symm⟩
    · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,e⟩
      have u : act R (act R.symm y) = y := Subtype.ext (R.apply_symm_apply _)
      refine ⟨t,ht,_,⟨act R.symm y,show act R (act R.symm y) ∈ s by rwa [u],rfl⟩,?_⟩
      apply R.injective
      change R (t • R.symm y.val) = R x
      rw [map_smul,R.apply_symm_apply]
      exact e
  rw [eq,R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]
end

section
open Set
open scoped ContDiff

theorem log_profile_equation {u : ℝ → ℝ} {D k c : ℝ}
    (hu : ContDiffOn ℝ ∞ u (Icc (-1) 1))
    (el : let g := fun t => Real.exp (u t / 2)
          ∀ t ∈ Ioo (-1 : ℝ) 1,
          -((1-t^2)*deriv (deriv g) t - D*t*deriv g t) =
          D*g t*Real.log (g t)+(c+k^2*t^2/4)*g t) :
    logProfileEquation D k (-2*c) u := by
  let g := fun t => Real.exp (u t / 2)
  have ho : ContDiffOn ℝ 2 u (Ioo (-1) 1) :=
    contDiffOn_infty.mp (hu.mono Ioo_subset_Icc_self) 2
  have H (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt g (g t * (deriv u t / 2)) t :=
    (((ho.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.div_const 2).exp
  intro t ht
  have h1 : ContDiffOn ℝ 1 (deriv u) (Ioo (-1) 1) :=
    ho.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 := ((h1.differentiableOn (by norm_num)).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  have h3 : deriv g =ᶠ[nhds t] (g * fun r => deriv u r / 2) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (H r hr).deriv
  have h4 := el t ht
  change -((1-t^2)*deriv (deriv g) t - D*t*deriv g t) =
          D*g t*Real.log (g t)+(c+k^2*t^2/4)*g t at h4
  rw [h3.deriv_eq, ((H t ht).mul (h2.div_const 2)).deriv, (H t ht).deriv,
    show Real.log (g t) = u t / 2 from Real.log_exp _] at h4
  apply mul_left_cancel₀ (show g t ≠ 0 from (Real.exp_pos _).ne')
  linear_combination -2*h4
end

end TiltedSphere
