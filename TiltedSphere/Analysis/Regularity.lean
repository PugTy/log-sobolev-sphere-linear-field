import TiltedSphere.Analysis.Continuity

/-! Use cancellation of the constant terms to sum second derivatives of cap averages. Extend the limit to a twice continuously differentiable ambient solution. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Real

variable {d : ℕ}

def kernelWeight (n : ℕ) (a y : unitSphere d) := 1 + ((n:ℝ)+1) * dist y a ^ 2

lemma avg_cap_sq (hd : 0 < d) (n : ℕ) (a : unitSphere d) :
    capAverage (fun x : unitSphere d => cap a x.val ^ 2) n a =
      (((n:ℝ)+d/2)/(n+d))*((n+1+d/2)/(n+1+d)) := by
  have h := avg_cap hd (n+1) a
  unfold capAverage moment at *
  simp only [pow_succ',capScale,Nat.cast_succ,← mul_assoc] at h ⊢
  have : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp at h ⊢
  linarith

lemma avg_poly (hd : 0 < d) (n : ℕ) (a : unitSphere d)
    (b c e : ℝ) :
    capAverage (fun x : unitSphere d => b + c*cap a x.val + e*cap a x.val^2) n a =
      b + c*(((n:ℝ)+d/2)/(n+d)) + e*((((n:ℝ)+d/2)/(n+d))*((n+1+d/2)/(n+1+d))) := by
  rw [← avg_cap_sq hd n a,← avg_cap hd n a,← avg_affine hd (cap_int a)]
  have i : Integrable (fun x : unitSphere d => b+c*cap a x.val) (sigma d) :=
    (integrable_const _).add ((cap_int a).const_mul _)
  have j := moment_int a (f:=fun x => cap a x.val ^ 2) (cont_int (by unfold cap; fun_prop)) n
  unfold capAverage moment
  simp_rw [add_mul (b + _) (e*_),mul_assoc e]
  rw [integral_add (moment_int a i n) (j.const_mul e),integral_const_mul]
  ring

lemma avg_weight (hd : 0 < d) (n : ℕ) (a : unitSphere d) :
    capAverage (kernelWeight n a · ^ 2) n a ≤ 1 + 4*(d:ℝ) + 4*d*(d+2) := by
  let N := (n:ℝ)+1
  let D := (d:ℝ)
  have t : 1 ≤ D := by unfold D; exact_mod_cast hd
  have p : 0 < D := by linarith
  have e : (fun y => kernelWeight n a y ^ 2) = fun y =>
      (1+4*N)^2 + (-(8*N*(1+4*N)))*cap a y.val + 16*N^2*cap a y.val^2 := by
    funext y
    unfold kernelWeight N
    rw [cap_dist]
    ring
  rw [e,avg_poly hd]
  have i : 0 < N := by unfold N; positivity
  change _ ≤ 1+4*D+4*D*(D+2)
  calc
    _ = 1+4*D*(N/(n+D))+4*D*(D+2)*(N/(n+D))*(N/(n+1+D)) := by
      unfold D N at *
      field_simp
      ring
    _ ≤ _ := by
      have j : N/((n:ℝ)+D) ≤ 1 := (div_le_one (by positivity)).mpr (by unfold N; linarith)
      have k : N/((n:ℝ)+1+D) ≤ 1 := (div_le_one (by positivity)).mpr (by unfold N; linarith)
      apply add_le_add (add_le_add_right (mul_le_of_le_one_right (by positivity) j) _)
      exact (mul_le_of_le_one_right (by positivity) k).trans (mul_le_of_le_one_right (by positivity) j)

lemma frac_weight {α : ℝ} (p : 0 < α) (l : α < 1) (n : ℕ) (a y : unitSphere d) :
    dist y a ^ α ≤ kernelWeight n a y / ((n:ℝ)+1)^(α/2) := by
  rw [le_div_iff₀ (by positivity)]
  have e : dist y a ^ α = (dist y a ^ 2) ^ (α/2) := by
    rw [← Real.rpow_natCast_mul dist_nonneg]
    norm_num
    rw [show (2:ℝ)*(α/2) = α by ring]
  rw [e,mul_comm,← Real.mul_rpow (by positivity) (sq_nonneg _)]
  unfold kernelWeight
  have z : 0 ≤ ((n:ℝ)+1)*dist y a ^ 2 := by positivity
  generalize ((n:ℝ)+1)*dist y a ^ 2 = t at *
  by_cases h : 1 ≤ t
  · exact (Real.rpow_le_self_of_one_le h (by linarith : α/2 ≤ 1)).trans (by linarith)
  linarith [Real.rpow_le_one z (le_of_not_ge h) (by linarith : 0 ≤ α/2)]

lemma real_smul_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (x : F) :
    ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul _ _

lemma kernel_bounds {x : ambientSpace d} (hx : x ≠ 0) {B : ℝ} (p : 0 ≤ B)
    (j : ‖fderiv ℝ TiltedSphere.normalizeVector x‖^2 ≤ B) (n : ℕ) (y : unitSphere d)
    (b : ‖radialCapDeriv x y‖ ≤ B) (c : ‖radialCapSecondDeriv x y‖ ≤ B) :
    ‖capKernelDeriv n x y‖ ≤ 2*((n:ℝ)+1)*B*kernelWeight n (radialProjection x) y*radialCap x y^n ∧
    ‖capKernelSecondDeriv n x y‖ ≤ 2*((n:ℝ)+1)*B*kernelWeight n (radialProjection x) y*radialCap x y^n := by
  have q : 0 ≤ radialCap x y := (cap_range _ _).1
  have t : radialCap x y ≤ 1 := (cap_range _ _).2
  have u : ((n:ℝ)+2)*radialCap x y^(n+1) ≤ 2*(n+1)*radialCap x y^n := by
    rw [pow_succ]
    exact mul_le_mul (by linarith) (mul_le_of_le_one_right (by positivity) t)
      (by positivity) (by positivity)
  have v : ‖radialCapDeriv x y‖^2 ≤ dist y (radialProjection x)^2*B := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (slope_cap hx y) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left j (sq_nonneg _)
  unfold kernelWeight capKernelDeriv capKernelSecondDeriv
  have l := mul_le_mul_of_nonneg_left v (show 0 ≤ ((n:ℝ)+2)*(n+1)*radialCap x y^n by positivity)
  have i : 0 ≤ ((n:ℝ)+1)*B*radialCap x y^n*dist y (radialProjection x)^2*n := by positivity
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul u b (norm_nonneg _) (by positivity)).trans
    nlinarith [show 0 ≤ ((n:ℝ)+1)^2*B*radialCap x y^n*dist y (radialProjection x)^2 by positivity]
  refine (norm_add_le ((((n:ℝ)+2)*radialCap x y^(n+1)) • radialCapSecondDeriv x y) _).trans ?_
  rw [real_smul_norm _ (radialCapSecondDeriv x y),Real.norm_of_nonneg (by positivity),ContinuousLinearMap.norm_smulRight_apply,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul u c (norm_nonneg (radialCapSecondDeriv x y)) (by positivity)]
end

section
open MeasureTheory Filter Topology Set

variable {d : ℕ}

lemma scale_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F)
    {t : ℝ} (p : 0 < t) (h : t • v = 0) : v = 0 := (smul_eq_zero.mp h).resolve_left p.ne'

lemma zero_jets (hd : 0 < d) (n : ℕ) {x : ambientSpace d} (hx : x ≠ 0) :
    (∫ y, capKernelDeriv n x y ∂sigma d) = 0 ∧ (∫ y, capKernelSecondDeriv n x y ∂sigma d) = 0 := by
  have j := constant_jets n hx
  simp only [radialAverageDeriv,radialAverageSecondDeriv,one_smul] at j
  exact ⟨scale_zero _ (cap_scale_pos hd _) j.1,scale_zero (F:=ambientSpace d →L[ℝ] ambientSpace d →L[ℝ] ℝ)
    (∫ y, capKernelSecondDeriv n x y ∂sigma d) (cap_scale_pos hd _) j.2⟩

def derivativeBound (d : ℕ) (B C α : ℝ) (n : ℕ) :=
  (8*B*C*(1+4*d+4*d*(d+2))) * (((n:ℝ)+1) / ((n:ℝ)+1)^(α/2))

lemma cancel_estimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hd : 0 < d) {r : unitSphere d → ℝ} (cr : Continuous r)
    {C α : ℝ} (pc : 0 ≤ C) (p : 0 < α) (l : α < 1)
    (h : ∀ y a, |r y-r a| ≤ C * dist y a ^ α)
    {B : ℝ} (bp : 0 ≤ B) (n : ℕ) (a : unitSphere d)
    {T : unitSphere d → F} (ct : Continuous T) (z : (∫ y, T y ∂sigma d) = 0)
    (b : ∀ y, ‖T y‖ ≤ 2*((n:ℝ)+1)*B*kernelWeight n a y*cap a y.val^n) :
    ‖capScale d (n+2) • ∫ y, r y • T y ∂sigma d‖ ≤ derivativeBound d B C α n := by
  let L := 2*((n:ℝ)+1)*B*C/((n:ℝ)+1)^(α/2)
  have lp : 0 ≤ L := by unfold L; positivity
  have i : Integrable T (sigma d) :=
    ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun y => r y • T y) (sigma d) :=
    (cr.smul ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ y, r y • T y ∂sigma d) = ∫ y, (r y-r a) • T y ∂sigma d := by
    simp_rw [sub_smul]
    rw [integral_sub j (show Integrable (fun y => r a • T y) (sigma d) from i.smul (r a)),integral_smul,z,smul_zero,sub_zero]
  have v : ‖∫ y, (r y-r a) • T y ∂sigma d‖ ≤ L*moment a (kernelWeight n a · ^ 2) n := by
    unfold moment
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((moment_int a (cont_int (by unfold kernelWeight; fun_prop)) n).const_mul L)
    filter_upwards with y
    rw [norm_smul,Real.norm_eq_abs]
    have w : 0 ≤ kernelWeight n a y := by unfold kernelWeight; positivity
    apply (mul_le_mul ((h y a).trans (mul_le_mul_of_nonneg_left (frac_weight p l n a y) pc))
      (b y) (norm_nonneg _) (by positivity)).trans
    unfold L
    exact le_of_eq (by ring)
  have scale : capScale d (n+2) ≤ 4*capScale d n := by
    linarith [ratio_two hd (n+1),ratio_two hd n]
  rw [e,norm_smul,Real.norm_of_nonneg (cap_scale_pos hd _).le]
  apply (mul_le_mul scale v (norm_nonneg _) (mul_nonneg (by norm_num) (cap_scale_pos hd n).le)).trans
  have w := mul_le_mul_of_nonneg_left (avg_weight hd n a) lp
  unfold capAverage at w
  unfold derivativeBound
  unfold L at *
  convert mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring

lemma local_jets (hd : 0 < d) {r : unitSphere d → ℝ} (cr : Continuous r)
    {C α : ℝ} (pc : 0 ≤ C) (p : 0 < α) (l : α < 1)
    (h : ∀ y a, |r y-r a| ≤ C * dist y a ^ α)
    {x : ambientSpace d} (hx : x ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ t ∈ 𝓝 x, t ⊆ puncturedSpace d ∧ ∀ z ∈ t, ∀ n,
      ‖radialAverageDeriv r n z‖ ≤ derivativeBound d B C α n ∧ ‖radialAverageSecondDeriv r n z‖ ≤ derivativeBound d B C α n := by
  obtain ⟨P,s,hs,ss,b⟩ := locally_bounded_uniformly (is_open_punctured_space d) hx continuous_on_radial_cap_deriv
  obtain ⟨R,t,ht,st,e⟩ := locally_bounded_uniformly (F:=@radialCapSecondDeriv d) (is_open_punctured_space d) hx continuous_on_radial_cap_second_deriv
  let L := ‖fderiv ℝ (@TiltedSphere.normalizeVector d) x‖^2+1
  have j : ∀ᶠ (z : ambientSpace d) in 𝓝 x, ‖fderiv ℝ (@TiltedSphere.normalizeVector d) z‖^2 < L :=
    (((TiltedSphere.smooth_unit hx).fderiv_right (m:=1) (by norm_num)).continuousAt.norm.pow 2)
      (gt_mem_nhds (show ‖fderiv ℝ (@TiltedSphere.normalizeVector d) x‖^2 < L by unfold L; linarith))
  let B := max L (max P R)
  have bp : 0 ≤ B := le_max_of_le_left (by unfold L; positivity)
  refine ⟨B,bp,_,inter_mem (inter_mem hs ht) j,fun z hz => ss hz.1.1,?_⟩
  intro z hz n
  have nz : z ≠ 0 := ss hz.1.1
  have m : ‖fderiv ℝ (@TiltedSphere.normalizeVector d) z‖^2 ≤ B :=
    le_max_of_le_left (le_of_lt (show ‖fderiv ℝ (@TiltedSphere.normalizeVector d) z‖^2 < L from hz.2))
  have g (y : unitSphere d) := kernel_bounds nz bp m n y
    (le_max_of_le_right (le_max_of_le_left (b z hz.1.1 y)))
    (le_max_of_le_right (le_max_of_le_right (e z hz.1.2 y)))
  exact ⟨cancel_estimate hd cr pc p l h bp n (radialProjection z)
    (continuous_slice (show z ∈ puncturedSpace d from nz) (continuous_on_cap_kernel_deriv n)) (zero_jets hd n nz).1
    (fun y => (g y).1), cancel_estimate hd cr pc p l h bp n (radialProjection z)
    (continuous_slice (show z ∈ puncturedSpace d from nz) (continuous_on_cap_kernel_second_deriv n)) (zero_jets hd n nz).2
    (fun y => (g y).2)⟩

def stepDenominator (d n : ℕ) := ((n:ℝ)+2)*(n+1+d)

lemma sum_budget (hd : 0 < d) {B C α : ℝ} (b : 0 ≤ B) (c : 0 ≤ C) (p : 0 < α) :
    Summable (fun n => derivativeBound d B C α n / stepDenominator d n) := by
  let M := (8*B*C*(1+4*d+4*d*(d+2)))
  have mp : 0 ≤ M := by unfold M; positivity
  apply Summable.of_nonneg_of_le (fun n => by unfold derivativeBound stepDenominator; positivity) _
    (((Real.summable_one_div_nat_add_rpow 1 (1+α/2)).mpr (by linarith)).mul_left M)
  intro n
  have e : ((n:ℝ)+1)*(n+1) ≤ stepDenominator d n := by unfold stepDenominator; nlinarith
  unfold derivativeBound
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) e).trans
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1), Real.rpow_add (by positivity),Real.rpow_one]
  unfold M
  exact le_of_eq (by field_simp)
end

section
open Filter Topology
set_option linter.unusedSectionVars false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {s : Set X}

lemma uniform_limit_of_summable_differences {f : ℕ → X → Y} {w : ℕ → ℝ} (sw : Summable w)
    (b : ∀ n x, x ∈ s → ‖f (n+1) x - f n x‖ ≤ w n) :
    ∃ g, TendstoUniformlyOn f g atTop s := by
  let v := fun n x => f (n+1) x - f n x
  refine ⟨fun x => (∑' n, v n x) + f 0 x,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_tsum_nat (f:=v) sw b) ε he] with N hN x hx
  specialize hN x hx
  unfold v at *
  rw [Finset.sum_range_sub (fun n => f n x)] at hN
  simp only [dist_eq_norm] at *
  convert hN using 2
  abel

lemma has_fderiv_at_of_uniform_limit {f : ℕ → X → Y} {D : ℕ → X → X →L[ℝ] Y} {g : X → Y} {G : X → X →L[ℝ] Y}
    (hs : IsOpen s) (h : ∀ n x, x ∈ s → HasFDerivAt (f n) (D n x) x)
    (u : TendstoUniformlyOn D G atTop s) (l : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∀ x ∈ s, HasFDerivAt g (G x) x := by
  have t : TendstoUniformlyOn (fderiv ℝ ∘ f) G atTop s := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp u ε he] with n hn x hx
    rw [Function.comp_apply,(h n x hx).fderiv]
    exact hn x hx
  exact fun _ hx => hasFDerivAt_of_tendsto_locally_uniformly_on' hs
    t.tendstoLocallyUniformlyOn (fun n x hx => (h n x hx).differentiableAt.differentiableWithinAt) l hx

lemma cont_diff_two_of_uniform_limits {f : ℕ → X → Y} {D : ℕ → X → X →L[ℝ] Y}
    {H : ℕ → X → X →L[ℝ] X →L[ℝ] Y} {g : X → Y} {w : ℕ → ℝ}
    (hs : IsOpen s) (df : ∀ n x, x ∈ s → HasFDerivAt (f n) (D n x) x)
    (dd : ∀ n x, x ∈ s → HasFDerivAt (D n) (H n x) x)
    (ch : ∀ n, ContinuousOn (H n) s)
    (l : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (sw : Summable w) (b : ∀ n x, x ∈ s → ‖D (n+1) x - D n x‖ ≤ w n ∧
      ‖H (n+1) x - H n x‖ ≤ w n) :
    ContDiffOn ℝ 2 g s ∧ ∀ x ∈ s,
      Tendsto (fun n => H n x) atTop (𝓝 (fderiv ℝ (fderiv ℝ g) x)) := by
  obtain ⟨G,u⟩ := uniform_limit_of_summable_differences (f:=D) (s:=s) sw (fun n x hx => (b n x hx).1)
  obtain ⟨J,v⟩ := uniform_limit_of_summable_differences (f:=H) (s:=s) sw (fun n x hx => (b n x hx).2)
  have a := has_fderiv_at_of_uniform_limit hs df u l
  have e (x) (hx : x ∈ s) : HasFDerivAt (fderiv ℝ g) (J x) x :=
    (has_fderiv_at_of_uniform_limit hs dd v (fun _ hz => u.tendsto_at hz) x hx).congr_of_eventuallyEq
      (Eventually.mono (hs.mem_nhds hx) fun z hz => (a z hz).fderiv)
  refine ⟨?_,fun x hx => by rw [(e x hx).fderiv]; exact v.tendsto_at hx⟩
  rw [show (2 : WithTop ℕ∞) = 0+1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun y hy => (a y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun y hy => (e y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact (v.continuousOn (Eventually.of_forall ch).frequently).congr (fun y hy => (e y hy).fderiv)
end

section
open Filter Topology Set

variable {d : ℕ} {f r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma diff_jets (hd : 0 < d) (cf : Continuous f) (cr : Continuous r)
    (h : weakPoisson f G r) (n : ℕ) {x : ambientSpace d} (hx : x ≠ 0) :
    radialAverageDeriv f (n+1) x - radialAverageDeriv f n x = (-(stepDenominator d (n+1))⁻¹) • radialAverageDeriv r (n+1) x ∧
    radialAverageSecondDeriv f (n+1) x - radialAverageSecondDeriv f n x = (-(stepDenominator d (n+1))⁻¹) • radialAverageSecondDeriv r (n+1) x := by
  let c := -(stepDenominator d (n+1))⁻¹
  have e : radialAverage f (n+1) - radialAverage f n = c • radialAverage r (n+1) := by
    funext z
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,radialAverage]
    rw [show n+1+2 = n+2+1 by omega,avg_step hd h]
    unfold c stepDenominator
    push_cast
    ring
  have j (z : ambientSpace d) (hz : z ≠ 0) : radialAverageDeriv f (n+1) z - radialAverageDeriv f n z = c • radialAverageDeriv r (n+1) z := by
    have a := (has_fderiv_at_radial_average cf (n+1) hz).sub (has_fderiv_at_radial_average cf n hz)
    rw [e] at a
    exact a.unique ((has_fderiv_at_radial_average cr _ hz).const_smul c)
  refine ⟨j x hx,?_⟩
  apply ((has_second_fderiv_at_radial_average cf (n+1) hx).sub (has_second_fderiv_at_radial_average cf n hx)).unique
  exact ((has_second_fderiv_at_radial_average cr (n+1) hx).const_smul c).congr_of_eventuallyEq
    (Eventually.mono ((is_open_punctured_space d).mem_nhds hx) fun z hz => j z hz)

lemma norm_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F}
    {M : ℝ} (h : ‖v‖ ≤ M) (d n : ℕ) : ‖(-(stepDenominator d n)⁻¹) • v‖ ≤ M / stepDenominator d n := by
  have p : 0 < stepDenominator d n := by unfold stepDenominator; positivity
  rw [norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg p.le,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 800000 in
theorem lift_limit (hd : 0 < d) (cf : Continuous f) (cr : Continuous r)
    (h : weakPoisson f G r) {C α : ℝ} (p : 0 < α) (l : α < 1)
    (b : ∀ y a, |r y-r a| ≤ C * dist y a ^ α) {x : ambientSpace d} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (f ∘ radialProjection) x ∧ Tendsto (fun n => radialAverageSecondDeriv f n x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (f ∘ radialProjection)) x)) := by
  obtain ⟨B,bp,t,ht,j,u⟩ := local_jets hd cr (abs_nonneg C) p l
    (fun y a => (b y a).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) hx
  have hs := isOpen_interior (s:=t)
  have nx := mem_interior_iff_mem_nhds.mpr ht
  have sub : interior t ⊆ puncturedSpace d := interior_subset.trans j
  have w := (summable_nat_add_iff 1).mpr (sum_budget hd bp (abs_nonneg C) p)
  have e := cont_diff_two_of_uniform_limits (f:=radialAverage f) (D:=radialAverageDeriv f) (H:=radialAverageSecondDeriv f) (g:=f ∘ radialProjection) hs
    (fun n z hz => has_fderiv_at_radial_average cf n (sub hz)) (fun n z hz => has_second_fderiv_at_radial_average cf n (sub hz))
    (fun n => (continuous_on_radial_average_second_deriv cf n).mono sub)
    (fun z _ => ((cap_approx hd cf).tendsto_at (radialProjection z)).comp (tendsto_add_atTop_nat 2)) w
    (by
      intro n z hz
      obtain ⟨a,c⟩ := diff_jets hd cf cr h n (sub hz)
      rw [a,c]
      exact ⟨norm_step (u z (interior_subset hz) (n+1)).1 _ _,
        norm_step (F:=ambientSpace d →L[ℝ] ambientSpace d →L[ℝ] ℝ) (v:=radialAverageSecondDeriv r (n+1) z) (u z (interior_subset hz) (n+1)).2 _ _⟩)
  exact ⟨hs.contDiffOn_iff.mp e.1 nx,e.2 x nx⟩
end

section
open MeasureTheory Filter Topology

variable {d : ℕ} {f r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma exists_cont_diff_extension (c : ∀ x : ambientSpace d, x ≠ 0 → ContDiffAt ℝ 2 (f ∘ radialProjection) x) :
    ∃ u : ambientSpace d → ℝ, ContDiff ℝ 2 u ∧ ∀ x : unitSphere d, u x.val = f x := by
  let b : ContDiffBump (0 : ambientSpace d) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  refine ⟨fun z => (1-b z)*(f ∘ radialProjection) z,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases h : x = 0
    · subst x
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.closedBall_mem_nhds (0:ambientSpace d) b.rIn_pos] with y hy
      simp [b.one_of_mem_closedBall hy]
    exact (contDiffAt_const.sub (b.contDiff (n:=2)).contDiffAt).mul (c x h)
  intro x
  have e : b.rOut ≤ dist x.val 0 := by simp [b]; norm_num
  simp [b.zero_of_le_dist e]

lemma trace_lap {u : ambientSpace d → ℝ} (e : ∀ x : unitSphere d, u x.val = f x)
    (c : ∀ z : ambientSpace d, z ≠ 0 → ContDiffAt ℝ 2 (f ∘ radialProjection) z) (x : unitSphere d) :
    sphereLaplacian u x = ∑ i, fderiv ℝ (fderiv ℝ (f ∘ radialProjection)) x.val (axisVec i) (axisVec i) := by
  apply Finset.sum_congr rfl
  intro i _
  let L := TiltedSphere.coordinateLine x.val i
  have l : L 0 = x.val := by simp [L,TiltedSphere.coordinateLine]
  have z : L 0 ≠ 0 := by rw [l]; exact TiltedSphere.val_ne_zero x
  have a : ∀ᶠ t in 𝓝 (0:ℝ), L t ≠ 0 :=
    (show Continuous L by unfold L TiltedSphere.coordinateLine; fun_prop).continuousAt.eventually_ne z
  have j : (fun t => u (TiltedSphere.normalizeVector (L t))) =ᶠ[𝓝 0] (f ∘ radialProjection) ∘ L := by
    filter_upwards [a] with t ht
    rw [← radial_projection_eq ht,e]
    rfl
  have k : deriv ((f ∘ radialProjection) ∘ L) =ᶠ[𝓝 0]
      fun t => fderiv ℝ (f ∘ radialProjection) (L t) (axisVec i) := by
    filter_upwards [a] with t ht
    exact (((c _ ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (has_deriv_at_coordinate_line x.val i t)).deriv
  have v := ((((c _ z).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    0 (has_deriv_at_coordinate_line x.val i 0)).clm_apply (hasDerivAt_const (0:ℝ) (axisVec i))
  refine j.deriv.deriv_eq.trans (k.deriv_eq.trans (v.deriv.trans ?_))
  rw [l,map_zero,add_zero]

theorem classical_solution_of_weak_poisson (hd : 0 < d) (cf : Continuous f) (cr : Continuous r)
    (h : weakPoisson f G r) {C α : ℝ} (p : 0 < α) (l : α < 1)
    (b : ∀ y a, |r y-r a| ≤ C * dist y a ^ α) :
    ∃ u : ambientSpace d → ℝ, ContDiff ℝ 2 u ∧ (∀ x : unitSphere d, u x.val = f x) ∧ sphereLaplacian u = r := by
  have c := fun z hz => (lift_limit hd cf cr h p l b (x:=z) hz).1
  obtain ⟨u,cu,e⟩ := exists_cont_diff_extension c
  refine ⟨u,cu,e,funext fun x => ?_⟩
  rw [trace_lap e c]
  have j := (lift_limit hd cf cr h p l b (TiltedSphere.val_ne_zero x)).2
  have t := ((cap_approx hd cr).tendsto_at x).comp (tendsto_add_atTop_nat 2)
  have w (i : Fin (d+1)) : Continuous (fun T : ambientSpace d →L[ℝ] ambientSpace d →L[ℝ] ℝ =>
      T (axisVec i) (axisVec i)) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have v := tendsto_finset_sum Finset.univ (fun i _ => (w i).continuousAt.tendsto.comp j)
  simp only [Function.comp_def,trace_radial_average cf h x] at v
  exact tendsto_nhds_unique v t
end

section
open MeasureTheory Filter Topology

variable {d : ℕ} {f r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma source_continuous {C α : ℝ} (p : 0 < α)
    (b : ∀ x y, |r x-r y| ≤ C * dist x y ^ α) : Continuous r := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have t : Tendsto (fun y => C*dist y x ^ α) (𝓝 x) (𝓝 0) := by
    have j := (continuous_const (y:=C)).mul
      ((Real.continuous_rpow_const p.le).comp (continuous_id.dist (continuous_const (y:=x))))
    simpa [Function.comp_def,Real.zero_rpow p.ne'] using j.tendsto x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [t.eventually (gt_mem_nhds he)] with y hy
  rw [Real.dist_eq]
  exact (b y x).trans_lt hy

lemma bounded_means (hd : 0 < d) (h : weakPoisson f G r) (cr : Continuous r) :
    ∃ g, Continuous g ∧ f =ᵐ[sigma d] g := by
  have i := h.1.1.integrable (by norm_num)
  obtain ⟨M,b⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
  have p := (norm_nonneg _).trans (b (pole d) (Set.mem_univ _))
  suffices ∃ g, Continuous g ∧ TendstoUniformly (capAverage f) g atTop by
    obtain ⟨g,c,t⟩ := this
    exact ⟨g,c,avg_identify hd i c t⟩
  apply uniform_of_steps (avg_cont i)
    (((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).mul_left M)
  intro n a
  have j : ‖capAverage r (n+1) a‖ ≤ M := by
    have e := avg_one hd a (n+1)
    unfold capAverage moment at *
    rw [norm_mul,Real.norm_of_nonneg (cap_scale_pos hd _).le]
    have w : ‖∫ x, r x * cap a x.val^(n+1) ∂sigma d‖ ≤
        ∫ x : unitSphere d, M * (1 * cap a x.val^(n+1)) ∂sigma d := by
      apply norm_integral_le_of_norm_le ((moment_int a (integrable_const 1) _).const_mul M)
      filter_upwards with x
      rw [norm_mul,one_mul,Real.norm_of_nonneg (pow_nonneg (cap_range a x).1 _)]
      exact mul_le_mul_of_nonneg_right (b x (Set.mem_univ _)) (pow_nonneg (cap_range a x).1 _)
    rw [integral_const_mul] at w
    apply (mul_le_mul_of_nonneg_left w (cap_scale_pos hd _).le).trans
    rw [mul_left_comm,e,mul_one]
  rw [avg_step hd h, norm_div,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(n+d)),
    abs_of_pos (by positivity : 0 < (n:ℝ)+1),Real.rpow_two,← mul_div_assoc,mul_one,sq]
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  apply (div_le_div_of_nonneg_right j (by positivity)).trans
  apply div_le_div_of_nonneg_left p (by positivity)
  gcongr

theorem schauder_regularity (hd : 0 < d) : schauder d := by
  intro f G r C α h p l b
  have cr := source_continuous p b
  obtain ⟨g,c,e⟩ := bounded_means hd h cr
  obtain ⟨u,cu,j,w⟩ := classical_solution_of_weak_poisson hd c cr (weak_congr e h) p l b
  refine ⟨u,cu,?_,w⟩
  filter_upwards [e] with x hx using hx.trans (j x).symm
end

end TiltedSphere
