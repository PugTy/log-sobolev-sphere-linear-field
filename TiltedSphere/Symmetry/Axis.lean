import TiltedSphere.Symmetry.Reflection

/-! Compare second moments under rotations of a minimizer. Use the resulting mixed moment identity to test for symmetry about a vertical mirror. -/

noncomputable section
namespace TiltedSphere

section
open Finset

theorem mixed_moment_eq_zero {a b m k : ℝ} (hk : 0 < k)
    (test : ∀ t : ℝ, -k^2*a ≤ -k^2*((a+2*t*m+t^2*b)/(1+t^2))) :
    m = 0 ∧ b ≤ a := by
  have H (t : ℝ) : 2*t*m+t^2*(b-a) ≤ 0 := by
    have h := le_of_mul_le_mul_left (neg_le_neg_iff.mp
      (by simpa only [neg_mul] using test t :
        -(k^2*a) ≤ -(k^2*((a+2*t*m+t^2*b)/(1+t^2))))) (by positivity)
    linarith [(div_le_iff₀ (by positivity : 0 < 1+t^2)).mp h]
  have ba : b ≤ a := by linarith [H 1,H (-1)]
  refine ⟨?_,ba⟩
  have p : 0 < 1+a-b := by linarith
  have h := H (m/(1+a-b))
  field_simp at h
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr ba)]

theorem mean_ne_zero_of_moment_bounds {d : ℕ} (hd : 0 < d) {a μ : ℝ} (b : Fin d → ℝ)
    (trace : a + ∑ i, b i = 1) (strict : ∀ i, b i < a)
    (stability : (d:ℝ)*(a-μ^2) ≤ 1-a) : μ ≠ 0 := by
  intro h
  letI : NeZero d := ⟨hd.ne'⟩
  have H := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin d)).Nonempty)
    (fun i _ => strict i)
  simp at H
  rw [h] at stability
  linarith
end

section
open Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {g : ambientSpace d → ℝ}

theorem latitude_iff_reflections : latitude g k ↔
    ∃ a : unitSphere d, (∀ x, k * TiltedSphere.axisHeight a x = k*height x) ∧
      ∀ n : ambientSpace d, ⟪a.val,n⟫ = 0 → ∀ x : unitSphere d,
        g x.val = g ((ℝ ∙ n)ᗮ.reflection x.val) := by
  constructor
  · rintro ⟨a,h,l⟩
    refine ⟨a,h,?_⟩
    intro n e x
    let R := (ℝ ∙ n)ᗮ.reflection
    have fix : R a.val = a.val :=
      reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr e)
    let y : unitSphere d := ⟨R x.val,mem_sphere_zero_iff_norm.mpr (by simp)⟩
    apply l x y
    change ⟪a.val,x.val⟫ = ⟪a.val,R x.val⟫
    exact (R.inner_map_map a.val x.val).symm.trans (by rw [fix])
  · rintro ⟨a,h,l⟩
    refine ⟨a,h,?_⟩
    intro x y he
    have e : ⟪a.val,x.val-y.val⟫ = 0 := by
      rw [inner_sub_right,sub_eq_zero]; exact he
    simpa only [reflection_sub (show ‖x.val‖ = ‖y.val‖ by simp)] using l _ e x
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ}

def orderAlternative (d : ℕ) (k : ℝ) :=
  ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g → (∀ x : unitSphere d, 0 < g x.val) →
    ¬ latitude g k → 0 < k ∧
    ∃ (a : unitSphere d) (u : ambientSpace d → ℝ), height a = 0 ∧ classicalSolution (potential k (functional k v)) u ∧
      (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → u (mirror a x.val) < u x.val) ∧
      (∀ x : unitSphere d, 0 < height x → u (mirror (pole d) x.val) < u x.val) ∧
      ∃ r b : ℝ, ∀ t : ℝ, -k^2*r ≤ -k^2*((r+2*t*
        (∫ x, TiltedSphere.axisHeight a x * (height x * u x.val^2) ∂sigma d)+t^2*b)/(1+t^2))

theorem order_iff (hd : 0 < d) : buildFrame d k ↔ orderAlternative d k := by
  constructor
  · intro h v g m b p n
    exact (n ((build_frame_iff hd).mp h v g m b p)).elim
  · intro h v g m b p n
    obtain ⟨hk,a,u,ha,e,l,r,A,B,test⟩ := h v g m b p n
    exact (two_orders hd e a ha l r (mixed_moment_eq_zero hk test).1).elim
end

section
open MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {g : ambientSpace d → ℝ}
noncomputable def barycenter (g : ambientSpace d → ℝ) :=
  ∫ x : unitSphere d, (g x.val^2) • x.val ∂sigma d
theorem mean_pair (a : unitSphere d) (cg : Continuous g) :
    ⟪a.val,barycenter g⟫ = ∫ x, max (TiltedSphere.axisHeight a x) 0 *
      (g x.val^2-g (mirror a x.val)^2) ∂sigma d := by
  have c : Continuous (fun x : unitSphere d => g x.val^2 • x.val) := by fun_prop
  have i := c.integrable_of_hasCompactSupport (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  have ch : Continuous (TiltedSphere.axisHeight a) := by unfold TiltedSphere.axisHeight; fun_prop
  have cf : Continuous (fun x : unitSphere d => g x.val^2) := by fun_prop
  refine Eq.trans ?_ (integral_pair_positive (act_cont (mirror a)) (sigma_invariant _)
    ch cf (mirror_axis a))
  unfold barycenter
  change (innerSL ℝ a.val) (∫ x : unitSphere d, g x.val^2 • x.val ∂sigma d) = _
  rw [← (innerSL ℝ a.val).integral_comp_comm i]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪a.val,g x.val^2 • x.val⟫ = _
  rw [real_inner_smul_right,mul_comm]
  rfl

theorem mean_strict (a : unitSphere d) (cg : Continuous g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (s : ∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g (mirror a x.val) < g x.val) :
    0 < ⟪a.val,barycenter g⟫ := by
  rw [mean_pair a cg]
  let f := fun x : unitSphere d => max (TiltedSphere.axisHeight a x) 0 * (g x.val^2-g (mirror a x.val)^2)
  have cm := (mirror a).continuous
  have cf : Continuous f := by unfold f TiltedSphere.axisHeight; fun_prop
  have pos (x : unitSphere d) (h : 0 < TiltedSphere.axisHeight a x) : 0 < f x :=
    mul_pos (lt_max_of_lt_left h) (sub_pos.mpr
      (pow_lt_pow_left₀ (s x h) (p (act (mirror a) x)).le (by norm_num)))
  refine integral_pos_of_integrable_nonneg_nonzero cf
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    (x:=a) (pos a (by simp [TiltedSphere.axis_height_self])).ne'
  intro x
  rcases le_or_gt (TiltedSphere.axisHeight a x) 0 with l|l
  · simp [max_eq_right l]
  exact (pos x l).le

theorem mean_axis (symm : ∀ a : unitSphere d, ⟪a.val,barycenter g⟫ = 0 →
    ∀ x : unitSphere d, g x.val = g (mirror a x.val)) : latitude g 0 := by
  obtain ⟨a,r,h⟩ : ∃ (a : unitSphere d) (r : ℝ), barycenter g = r • a.val := by
    by_cases h : barycenter g = 0
    · exact ⟨pole d,0,by simp [h]⟩
    exact ⟨⟨‖barycenter g‖⁻¹ • barycenter g,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) h⟩,‖barycenter g‖,(smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm⟩
  apply latitude_iff_reflections.mpr
  refine ⟨a,by simp,?_⟩
  intro n hn x
  by_cases z : n = 0
  · rw [reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr
      (show ⟪n,x.val⟫ = 0 by simp [z]))]
  let b : unitSphere d := ⟨‖n‖⁻¹ • n,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) z⟩
  have e : ⟪b.val,barycenter g⟫ = 0 := by
    rw [h,real_inner_comm]
    simp [b,real_inner_smul_left,real_inner_smul_right,hn]
  have eq : mirror b = (ℝ ∙ n)ᗮ.reflection := by
    unfold mirror
    change (ℝ ∙ (‖n‖⁻¹ • n))ᗮ.reflection = _
    simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr z)))]
  rw [← eq]
  exact symm b e x
end

section
open MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
def rotated (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (v : SobolevPair d) : SobolevPair d :=
  (v.1 ∘ act R,fun x => R.symm (v.2 (act R x)))

lemma rotated_admissible (m : isMinimizer k v) (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) :
    rotated R v ∈ admissible d :=
  ⟨m.1.1.pull R,(int_act R (fun x => v.1 x^2)).trans m.1.2⟩

lemma functional_rotated (k : ℝ) (v : SobolevPair d) (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) :
    functional k (rotated R v) = functional k v + k^2/4 *
      (axisMoment v.1 (pole d) - axisMoment v.1 (act R (pole d))) := by
  have e : (∫ x, height x^2 * v.1 (act R x)^2 ∂sigma d) = axisMoment v.1 (act R (pole d)) := by
    unfold axisMoment
    rw [← int_act R (fun x => TiltedSphere.axisHeight (act R (pole d)) x^2 * v.1 x^2)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← pole_height]
    simp only [TiltedSphere.axisHeight,act,R.inner_map_map]
  have j := int_act R (fun x => v.1 x^2 * Real.log (v.1 x^2))
  simp only [functional,perturbation,rotated,Function.comp_apply,energy_pull,j,e]
  simp only [axisMoment,pole_height]
  ring

lemma axis_max (m : isMinimizer k v) (a : unitSphere d) :
    -k^2 * axisMoment v.1 (pole d) ≤ -k^2 * axisMoment v.1 a := by
  let R := (ℝ ∙ ((pole d).val-a.val))ᗮ.reflection
  have e : act R (pole d) = a := Subtype.ext (reflection_sub (by simp))
  have q := m.2 _ (rotated_admissible m R)
  rw [functional_rotated,e] at q
  linarith
end

section
open MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
lemma tilt_axis (a : unitSphere d) (ha : height a = 0) (t : ℝ) :
    ∃ b : unitSphere d, ∀ x, (1+t^2)*TiltedSphere.axisHeight b x^2 = (height x+t*TiltedSphere.axisHeight a x)^2 := by
  let u := (pole d).val+t • a.val
  have n : ‖u‖^2 = 1+t^2 := by
    have e : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
    simp [u,norm_add_sq_real,real_inner_smul_right,e,norm_smul]
  have p : u ≠ 0 := fun h => by rw [h,norm_zero] at n; nlinarith
  refine ⟨⟨‖u‖⁻¹ • u,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) p⟩,?_⟩
  intro x
  rw [← pole_height,← n]
  change ‖u‖^2*⟪‖u‖⁻¹ • u,x.val⟫^2 = _
  rw [← mul_pow,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr p),
    one_mul]
  simp [u,inner_add_left,real_inner_smul_left,TiltedSphere.axisHeight]

theorem rotation_bound {G : unitSphere d → ambientSpace d} {f : unitSphere d → ℝ} (m : isMinimizer k (f,G))
    (cf : Continuous f) (a : unitSphere d) (ha : height a = 0) (t : ℝ) :
    -k^2 * axisMoment f (pole d) ≤ -k^2 *
      ((axisMoment f (pole d)+2*t*(∫ x, TiltedSphere.axisHeight a x * (height x*f x^2) ∂sigma d) +
        t^2*axisMoment f a)/(1+t^2)) := by
  obtain ⟨b,h⟩ := tilt_axis a ha t
  refine (axis_max m b).trans_eq ?_
  change -k^2 * axisMoment f b = _
  congr 1
  apply (eq_div_iff (by positivity : 1+t^2 ≠ 0)).mpr
  have ca : Continuous (TiltedSphere.axisHeight a) := by unfold TiltedSphere.axisHeight; fun_prop
  have cz : Continuous (height (d:=d)) := by unfold height; fun_prop
  simp only [axisMoment,pole_height]
  rw [← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
    ← integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  linear_combination f x^2 * h x
end

section
open MeasureTheory Submodule

variable {d : ℕ} {k : ℝ} {g : ambientSpace d → ℝ} {G : unitSphere d → ambientSpace d}

theorem strict_axis (hk : 0 < k) (reg : minimizerRegularity d k)
    (m : isMinimizer k (TiltedSphere.restrictToSphere g,G)) (c : ContDiff ℝ 2 g)
    (p : ∀ x : unitSphere d, 0 < g x.val) (e : eulerLagrange (potential k (functional k (TiltedSphere.restrictToSphere g,G))) g)
    (a : unitSphere d) (ha : height a = 0) :
    axisMoment (TiltedSphere.restrictToSphere g) a < axisMoment (TiltedSphere.restrictToSphere g) (pole d) := by
  let R := (ℝ ∙ ((pole d).val-a.val))ᗮ.reflection
  have ra : act R (pole d) = a := Subtype.ext (reflection_sub (by simp))
  let v : SobolevPair d := (TiltedSphere.restrictToSphere g,G)
  let w := rotated R v
  have l := axis_max m a
  refine lt_of_le_of_ne (le_of_mul_le_mul_left (a:=k^2) (by linarith) (by positivity)) ?_
  intro tie
  have j : functional k w = functional k v := by
    unfold w
    rw [functional_rotated,ra]
    change axisMoment v.1 a = axisMoment v.1 (pole d) at tie
    rw [tie,sub_self,mul_zero,add_zero]
  have mw : isMinimizer k w := ⟨rotated_admissible m R,fun z hz => j.le.trans (m.2 z hz)⟩
  obtain ⟨u,b⟩ := reg w mw
  have cu : Continuous (TiltedSphere.restrictToSphere u) := b.1.continuous.comp continuous_subtype_val
  have cr : Continuous (TiltedSphere.restrictToSphere (g ∘ R)) :=
    (c.continuous.comp R.continuous).comp continuous_subtype_val
  have same := (cu.ae_eq_iff_eq cr (μ:=sigma d)).mp (by
    filter_upwards [b.2.2.2.1] with x hx
    exact hx.symm.trans (abs_of_pos (p (act R x))))
  have L := b.2.2.2.2 (pole d)
  have s : u (pole d).val = g a.val :=
    (congrFun same (pole d)).trans (congrArg (TiltedSphere.restrictToSphere g) ra)
  rw [← arc_lap,same,arc_lap,lap_isometry c,ra,s,j] at L
  have T := e a
  have z1 : height (pole d) = 1 := by rw [← pole_height,TiltedSphere.axis_height_self]
  unfold potential at L T
  rw [z1] at L
  rw [ha] at T
  change -sphereLaplacian g a = d*(g a.val * Real.log (g a.val))+(functional k v+k^2*0^2/4)*g a.val at T
  linarith [show 0 < k^2*g a.val from mul_pos (by positivity) (p a)]
end

end TiltedSphere
