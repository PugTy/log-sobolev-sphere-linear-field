import TiltedSphere.Symmetry.Axis

/-! Perturb a minimizer in the height direction and bound the entropy remainder. Exclude equatorial symmetry in a positive field and deduce the ordering needed for axial symmetry. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology

def surplus (u : ℝ) := (1+u)*Real.log (1+u)-u

lemma surplus_bound {u : ℝ} (h : |u| ≤ 1/2) :
    |surplus u - u^2/2| ≤ 4*|u|^3 := by
  have b := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at b
  have p : |(-u + u^2/2) + Real.log (1+u)| ≤ 2*|u|^3 := by
    refine b.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ |u|^3 by positivity)]
  have q : |1+u| ≤ 3/2 := by linarith [abs_add_le 1 u,abs_one (α:=ℝ)]
  rw [show surplus u - u^2/2 =
    (1+u)*((-u+u^2/2)+Real.log (1+u))-u^3/2 by unfold surplus; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul q p (abs_nonneg _) (by norm_num),show 0 ≤ |u|^3 by positivity]

lemma raw_bound {u : ℝ} (h : |u| ≤ 1/2) :
    |(1+u)^2 * Real.log ((1+u)^2) - (2*u+3*u^2)| ≤ 13*|u|^3 := by
  have a : 0 < 1+u := by linarith [(abs_le.mp h).1]
  rw [Real.log_pow, Nat.cast_ofNat]
  rw [show (1+u)^2 * (2*Real.log (1+u)) - (2*u+3*u^2) =
    (2*(1+u))*(surplus u-u^2/2)+u^3 by unfold surplus; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 2*(1+u))]
  nlinarith [mul_le_mul (show 2*(1+u) ≤ 3 by linarith [(abs_le.mp h).2])
    (surplus_bound h) (abs_nonneg _) (by norm_num)]

lemma mass_bound {t m : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) (c : |m| ≤ 1) :
    |surplus (t^2*m)| ≤ 5*t^3 := by
  have p : |t^2*m| ≤ t^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_right (sq_nonneg _) c
  have q : |t^2*m| ≤ t := p.trans (by nlinarith)
  have e := surplus_bound (q.trans b)
  have j := mul_le_mul p q (abs_nonneg _) (sq_nonneg _)
  have k := pow_le_pow_left₀ (abs_nonneg _) q 3
  have u := abs_sub (surplus (t^2*m)) (0:ℝ)
  have w := abs_sub_le (surplus (t^2*m)) ((t^2*m)^2/2) 0
  rw [sub_zero,sub_zero,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)] at w
  nlinarith [show 0 ≤ t^3 by positivity]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

def trialAmplitude (r : ℝ) := (1+r)/Real.sqrt (1+r^2)
def trialIncrement (r : ℝ) := 2*r/(1+r^2)
lemma amp_sq (r : ℝ) : trialAmplitude r^2 = 1+trialIncrement r := by
  rw [trialAmplitude,div_pow,Real.sq_sqrt (by positivity),trialIncrement]
  field_simp
  ring
lemma amp_both (r : ℝ) : trialAmplitude r^2 + trialAmplitude (-r)^2 = 2 := by
  rw [amp_sq,amp_sq]
  unfold trialIncrement
  ring
lemma amp_smooth (t : ℝ) : ContDiff ℝ ∞ (fun z => trialAmplitude (t*z)) := by
  unfold trialAmplitude
  exact ContDiff.div (by fun_prop) (by exact ContDiff.sqrt (by fun_prop) (by intro; positivity))
    (by intro; positivity)
lemma has_deriv_at_trial_amplitude (t z : ℝ) : HasDerivAt (fun y => trialAmplitude (t*y))
    (t/(1+(t*z)^2)*trialAmplitude (-(t*z))) z := by
  have p := (hasDerivAt_id' z).const_mul t
  have q : 0 < 1+(t*z)^2 := by positivity
  have e := (p.const_add 1).div (((p.pow 2).const_add 1).sqrt q.ne') (Real.sqrt_pos.mpr q).ne'
  apply e.congr_deriv
  simp only [trialAmplitude,Pi.pow_apply,neg_sq]
  have r := Real.sq_sqrt q.le
  have l := Real.sqrt_pos.mpr q
  field_simp
  rw [mul_pow] at r
  rw [r]
  push_cast
  ring
lemma entropy_bound {t z : ℝ} (p : 0 < t) (l : t ≤ 1/4) (h : |z| ≤ 1) :
    4*t^2*z^2-80*t^3 ≤ surplus (trialIncrement (t*z))+surplus (-trialIncrement (t*z)) := by
  let r := t*z
  let u := trialIncrement r
  have b : |r| ≤ t := by
    rw [show r=t*z from rfl,abs_mul,abs_of_pos p]
    exact mul_le_of_le_one_right p.le h
  have a : |u| ≤ 2*|r| := by
    simp only [u,trialIncrement,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_pos (show 0<1+r^2 by positivity)]
    exact div_le_self (by positivity) (by nlinarith)
  have c : |u| ≤ 1/2 := by linarith
  have e := (abs_le.mp (surplus_bound c)).1
  have j := (abs_le.mp (surplus_bound (u:= -u) (by rwa [abs_neg]))).1
  rw [abs_neg] at j
  have q : 2*r-u = r^2*u := by unfold u trialIncrement; field_simp; ring
  have b₁ : |2*r-u| ≤ t^2 := by
    rw [q,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith : |u| ≤ 1)).trans
      (pow_le_pow_left₀ (abs_nonneg _) b 2)
  have b₂ : |2*r+u| ≤ 4*t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have w := mul_le_mul b₁ b₂ (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul] at w
  have y := (le_abs_self _).trans w
  change 4*t^2*z^2-80*t^3 ≤ surplus u+surplus (-u)
  have v := pow_le_pow_left₀ (abs_nonneg u) (by linarith : |u| ≤ 2*t) 3
  unfold r at y
  linarith [show 0 < t^3 by positivity]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {k : ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

def poleLinear (x : ambientSpace d) := ⟪(pole d).val,x⟫
lemma pole_linear_smooth : ContDiff ℝ ∞ (poleLinear (d:=d)) := (innerSL ℝ (pole d).val).contDiff
lemma pole_linear_height (x : unitSphere d) : poleLinear x.val = height x := pole_height x

lemma trial_speed (x : unitSphere d) : ‖tangentGradient poleLinear x‖^2 = 1-height x^2 := by
  have e : gradient poleLinear x.val = (pole d).val := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left (pole_linear_smooth.differentiable (by simp) _)]
    exact congrArg (fun L : ambientSpace d →L[ℝ] ℝ => L w)
      ((innerSL ℝ (pole d).val).hasFDerivAt (x:=x.val)).fderiv
  unfold tangentGradient
  rw [e,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,← pole_height]
  simp [TiltedSphere.axisHeight]
  ring

def trial (t : ℝ) (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) : SobolevPair d :=
  (fun x => f x * trialAmplitude (t*height x), fun x => trialAmplitude (t*height x) • G x +
    f x • ((t/(1+(t*height x)^2)*trialAmplitude (-(t*height x))) • tangentGradient poleLinear x))

lemma trial_weak (h : isWeakGradient f G) (t : ℝ) :
    isWeakGradient (trial t f G).1 (trial t f G).2 := by
  have u := h.times ((amp_smooth t).comp pole_linear_smooth)
  change isWeakGradient (fun x => f x * trialAmplitude (t*poleLinear x.val)) (fun x => trialAmplitude (t*poleLinear x.val) • G x +
    f x • tangentGradient ((fun z => trialAmplitude (t*z)) ∘ poleLinear) x) at u
  simp_rw [grad_chain (has_deriv_at_trial_amplitude t) pole_linear_smooth,pole_linear_height] at u
  exact u

lemma trial_cont (cf : Continuous f) (t : ℝ) (G : unitSphere d → ambientSpace d) :
    Continuous (trial t f G).1 :=
  cf.mul ((amp_smooth t).continuous.comp (show Continuous (height (d:=d)) by unfold height; fun_prop))

def isEvenAcrossEquator (f : unitSphere d → ℝ) := ∀ x, f (flipPt (pole d) x) = f x
lemma trial_mass (m : isMinimizer k (f,G)) (cf : Continuous f) (e : isEvenAcrossEquator f) (t : ℝ) :
    trial t f G ∈ admissible d := by
  refine ⟨trial_weak m.1.1 t,?_⟩
  let w := fun x => (trial t f G).1 x^2
  have i := cont_int ((trial_cont cf t G).pow 2)
  have j := int_act (mirror (pole d)) w
  have s : (∫ x, w x + w (flipPt (pole d) x) ∂sigma d) = 2 := by
    have q : (∫ x, 2*f x^2 ∂sigma d) = 2 := by
      have n : (∫ x, f x^2 ∂sigma d) = 1 := m.1.2
      rw [integral_const_mul,n,mul_one]
    refine Eq.trans (integral_congr_ae ?_) q
    filter_upwards with x
    have l : height (flipPt (pole d) x) = -height x := by
      rw [← pole_height,← pole_height x]; exact mirror_axis _ _
    simp only [w,trial,e x,l,mul_neg]
    linear_combination f x^2 * amp_both (t*height x)
  have r : Integrable (fun x => w (flipPt (pole d) x)) (sigma d) :=
    (sigma_invariant (mirror (pole d))).integrable_comp_of_integrable i
  rw [integral_add (show Integrable w (sigma d) from i) r] at s
  change (∫ x, w x ∂sigma d) = 1
  change (∫ x, w (flipPt (pole d) x) ∂sigma d) = _ at j
  linarith
end

section
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma double_norm (a b c u : ℝ) (X Y : ambientSpace d) (e : a^2+b^2=2) :
    ‖a • X + u • ((c*b) • Y)‖^2 + ‖b • X + u • ((-(c*a)) • Y)‖^2 =
    2*‖X‖^2 + 2*c^2*u^2*‖Y‖^2 := by
  simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖X‖^2 + c^2*u^2*‖Y‖^2)*e

lemma trial_energy (t : ℝ) (x : unitSphere d) :
    ‖(trial t f G).2 x‖^2 + ‖(trial (-t) f G).2 x‖^2 ≤
      2*‖G x‖^2 + 2*t^2*f x^2*(1-height x^2) := by
  simp only [trial,neg_mul,neg_sq,neg_neg,neg_div]
  rw [double_norm _ _ _ _ _ _ (amp_both _)]
  rw [← trial_speed]
  have a : (t/(1+(t*height x)^2))^2 ≤ t^2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (by nlinarith))
  gcongr

def entropyIntegrand (s : ℝ) := s^2*Real.log (s^2)
lemma ent_product (x y : ℝ) :
    entropyIntegrand (x*y) = y^2*entropyIntegrand x+x^2*entropyIntegrand y := by
  by_cases a : x = 0
  · simp [entropyIntegrand,a]
  by_cases b : y = 0
  · simp [entropyIntegrand,b]
  unfold entropyIntegrand
  rw [mul_pow,Real.log_mul (by positivity) (by positivity)]
  ring

lemma trial_entropy {t : ℝ} (p : 0 < t) (l : t ≤ 1/4) (x : unitSphere d) :
    2*entropyIntegrand (f x) + f x^2*(4*t^2*height x^2-80*t^3) ≤
    entropyIntegrand ((trial t f G).1 x) + entropyIntegrand ((trial (-t) f G).1 x) := by
  simp only [trial,neg_mul,ent_product]
  have e := mul_le_mul_of_nonneg_left (entropy_bound p l (abs_height_le_one x)) (sq_nonneg (f x))
  have a : entropyIntegrand (trialAmplitude (t*height x))+entropyIntegrand (trialAmplitude (-(t*height x))) =
      surplus (trialIncrement (t*height x))+surplus (-trialIncrement (t*height x)) := by
    simp only [entropyIntegrand,amp_sq,surplus,trialIncrement,neg_sq,mul_neg,neg_div]
    ring
  rw [← a] at e
  linarith [congrArg (fun y => y * entropyIntegrand (f x)) (amp_both (t*height x))]

def functionalDensity (k : ℝ) (v : SobolevPair d) (x : unitSphere d) :=
  ‖v.2 x‖^2 + (-(d:ℝ)/2*entropyIntegrand (v.1 x)-k^2/4*(height x^2*v.1 x^2))

lemma local_bound (k : ℝ) {t : ℝ} (p : 0 < t) (l : t ≤ 1/4) (x : unitSphere d) :
    functionalDensity k (trial t f G) x + functionalDensity k (trial (-t) f G) x ≤
    2*functionalDensity k (f,G) x + (2*t^2+40*d*t^3)*f x^2 -
      (2*t^2*(1+d))*(height x^2*f x^2) := by
  have a := trial_energy (G:=G) (f:=f) t x
  have b := mul_le_mul_of_nonneg_left (trial_entropy (G:=G) (f:=f) p l x)
    (Nat.cast_nonneg (α:=ℝ) d)
  have c : (trial t f G).1 x^2+(trial (-t) f G).1 x^2 = 2*f x^2 := by
    simp only [trial,neg_mul]
    linear_combination f x^2 * amp_both (t*height x)
  simp only [functionalDensity]
  linarith [congrArg (fun y => k^2*height x^2*y) c]
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma integral_functional_density (k : ℝ) (v : SobolevPair d) (h : isWeakGradient v.1 v.2) (c : Continuous v.1) :
    Integrable (functionalDensity k v) (sigma d) ∧ (∫ x, functionalDensity k v x ∂sigma d) = functional k v := by
  have i : Integrable (fun x => ‖v.2 x‖^2) (sigma d) := h.2.1.norm.integrable_sq
  have j : Integrable (fun x => entropyIntegrand (v.1 x)) (sigma d) :=
    cont_int (Real.continuous_mul_log.comp (c.pow 2))
  have l : Integrable (fun x => height x^2*v.1 x^2) (sigma d) := cont_int (by unfold height; fun_prop)
  have a := j.const_mul (-(d:ℝ)/2)
  have b := l.const_mul (k^2/4)
  refine ⟨i.add (a.sub b),?_⟩
  unfold functionalDensity
  erw [integral_add i (a.sub b),integral_sub a b,integral_const_mul,integral_const_mul]
  rfl

lemma stable_trial (m : isMinimizer k (f,G)) (c : Continuous f) (e : isEvenAcrossEquator f)
    {t : ℝ} (p : 0 < t) (l : t ≤ 1/4) :
    (1+(d:ℝ))*axisMoment f (pole d) ≤ 1+20*d*t := by
  have w (s : ℝ) := trial_mass m c e s
  have i (s : ℝ) := integral_functional_density k (trial s f G) (w s).1 (trial_cont c s G)
  have j := integral_functional_density k (f,G) m.1.1 c
  have a := (cont_int (c.pow 2)).const_mul (2*t^2+40*d*t^3)
  have b : Integrable (fun x => height x^2*f x^2) (sigma d) := cont_int (by unfold height; fun_prop)
  have r := b.const_mul (2*t^2*(1+d))
  have u := integral_mono ((i t).1.add (i (-t)).1) (((j.1.const_mul 2).add a).sub r)
    (local_bound (f:=f) (G:=G) k p l)
  have n : (∫ x, f x^2 ∂sigma d) = 1 := m.1.2
  simp only [Pi.add_apply,Pi.sub_apply] at u
  erw [integral_add (i t).1 (i (-t)).1,integral_sub ((j.1.const_mul 2).add a) r,
    integral_add (j.1.const_mul 2) a,integral_const_mul,integral_const_mul,integral_const_mul,
    (i t).2,(i (-t)).2,j.2,n] at u
  simp only [axisMoment,pole_height]
  apply le_of_mul_le_mul_left _ (show 0 < 2*t^2 by positivity)
  linarith [m.2 _ (w t),m.2 _ (w (-t))]

lemma moment_bound_of_even (hd : 0 < d) (m : isMinimizer k (f,G)) (c : Continuous f) (e : isEvenAcrossEquator f) :
    (d:ℝ)*(axisMoment f (pole d)-(0:ℝ)^2) ≤ 1-axisMoment f (pole d) := by
  by_contra! h
  let r := (1+(d:ℝ))*axisMoment f (pole d)-1
  have hr : 0 < r := by unfold r; linarith
  let t := min (1/4) (r/(40*d))
  have p : 0 < t := by unfold t; positivity
  have u := stable_trial m c e p (min_le_left _ _)
  have w : t*(40*d) ≤ r := (le_div_iff₀ (by positivity : 0 < (40:ℝ)*d)).mp (min_le_right _ _)
  unfold r at w
  linarith
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

def transverseAxis (i : Fin d) : unitSphere d := ⟨EuclideanSpace.single i.succ 1,by simp⟩
lemma height_side (i : Fin d) : height (transverseAxis i) = 0 := by
  simp [height,transverseAxis,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero i)]

lemma moment_trace (m : isMinimizer k (f,G)) (c : Continuous f) :
    axisMoment f (pole d) + ∑ i : Fin d, axisMoment f (transverseAxis i) = 1 := by
  have i (a : unitSphere d) : Integrable (fun x => TiltedSphere.axisHeight a x^2 * f x^2) (sigma d) :=
    cont_int (by unfold TiltedSphere.axisHeight; fun_prop)
  unfold axisMoment
  rw [← integral_finset_sum _ (fun j _ => i (transverseAxis j)),
      ← integral_add (i _) (cont_int (by unfold TiltedSphere.axisHeight; fun_prop))]
  refine Eq.trans (integral_congr_ae ?_) (show (∫ x, f x^2 ∂sigma d) = 1 from m.1.2)
  filter_upwards with x
  have a : ∑ j : Fin (d+1), (x.val j)^2 = 1 := by
    simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq x.val).symm
  rw [Fin.sum_univ_succ] at a
  simp only [pole_height,← Finset.sum_mul,← add_mul]
  simp [transverseAxis,TiltedSphere.axisHeight,height,EuclideanSpace.inner_single_left,a]

lemma minimizer_not_even {v : SobolevPair d} {g : ambientSpace d → ℝ} (hd : 0 < d) (hk : 0 < k)
    (reg : minimizerRegularity d k) (m : isMinimizer k v) (b : minimizerRepresentative k v g)
    (p : ∀ x : unitSphere d, 0 < g x.val) : ¬ isEvenAcrossEquator (TiltedSphere.restrictToSphere g) := by
  intro e
  obtain ⟨G,mg,_,j⟩ := abs_min (weak_gradient_modulus hd) m b
  have c : Continuous (TiltedSphere.restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  have q : eulerLagrange (potential k (functional k (TiltedSphere.restrictToSphere g,G))) g := by rw [j]; exact b.2.2.2.2
  exact mean_ne_zero_of_moment_bounds hd _ (moment_trace mg c) (fun i => strict_axis hk reg mg b.1 p q _ (height_side i))
    (moment_bound_of_even hd mg c e) rfl
end

section
open Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {g : ambientSpace d → ℝ} {v : SobolevPair d}
def oppositePole (a : unitSphere d) : unitSphere d := ⟨-a.val,by simp⟩
lemma same_wall (a : unitSphere d) : mirror (oppositePole a) = mirror a := by
  unfold mirror
  change (ℝ ∙ (-a.val))ᗮ.reflection = _
  rw [← neg_one_smul ℝ a.val]
  simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0)))]

def prefersSide (g : ambientSpace d → ℝ) (a : unitSphere d) :=
  ∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g (mirror a x.val) < g x.val

lemma mirror_eq_of_half_sphere_eq (a : unitSphere d) (e : ∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g x.val = g (mirror a x.val)) :
    ∀ x : unitSphere d, g x.val = g (mirror a x.val) := by
  intro x
  rcases lt_trichotomy 0 (TiltedSphere.axisHeight a x) with h|h|h
  · exact e x h
  · rw [fix_mirror a x h.symm]
  have r := e (flipPt a x) (by rw [show TiltedSphere.axisHeight a (flipPt a x) = _ from mirror_axis a x]; exact neg_pos.mpr h)
  change g (mirror a x.val) = g (flipPt a (flipPt a x)).val at r
  rw [flip_twice] at r
  exact r.symm

lemma mirror_order_trichotomy (hd : 0 < d) (reg : minimizerRegularity d k) (m : isMinimizer k v) (b : minimizerRepresentative k v g)
    (p : ∀ x : unitSphere d, 0 < g x.val) (a : unitSphere d)
    (inv : k = 0 ∨ ∀ x, height (flipPt a x)^2 = height x^2) :
    (∀ x : unitSphere d, g x.val = g (mirror a x.val)) ∨ prefersSide g (oppositePole a) ∨ prefersSide g a := by
  rcases mirror_order hd reg m b p a inv with h|h|h
  · exact .inl (mirror_eq_of_half_sphere_eq a h)
  · right; left
    intro x hx
    rw [same_wall]
    have l : 0 < TiltedSphere.axisHeight a (flipPt a x) := by
      rw [show TiltedSphere.axisHeight a (flipPt a x) = _ from mirror_axis a x]
      simpa [oppositePole,TiltedSphere.axisHeight,inner_neg_left] using hx
    have r := h _ l
    change g (mirror a x.val) < g (flipPt a (flipPt a x)).val at r
    rw [flip_twice] at r
    exact r
  exact .inr (.inr h)

lemma zero_axis (hd : 0 < d) (reg : minimizerRegularity d 0) (m : isMinimizer 0 v) (b : minimizerRepresentative 0 v g)
    (p : ∀ x : unitSphere d, 0 < g x.val) : latitude g 0 := by
  apply mean_axis
  intro a ha
  rcases mirror_order_trichotomy hd reg m b p a (.inl rfl) with h|h|h
  · exact h
  · have l := mean_strict _ b.1.continuous p h
    simp [oppositePole,inner_neg_left,ha] at l
  exact (ha.not_gt (mean_strict a b.1.continuous p h)).elim
end

section
open Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {g : ambientSpace d → ℝ} {v : SobolevPair d}

lemma transverse_order (hd : 0 < d) (reg : minimizerRegularity d k) (m : isMinimizer k v) (b : minimizerRepresentative k v g)
    (p : ∀ x : unitSphere d, 0 < g x.val) (n : ¬ latitude g k) :
    ∃ a : unitSphere d, height a = 0 ∧ prefersSide g a := by
  by_contra no
  apply n
  apply latitude_iff_reflections.mpr
  refine ⟨pole d,fun x => by rw [pole_height],?_⟩
  intro u hu x
  by_cases q : u = 0
  · rw [reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr
      (show ⟪u,x.val⟫ = 0 by simp [q]))]
  let a : unitSphere d := ⟨‖u‖⁻¹ • u,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) q⟩
  have ha : ⟪(pole d).val,a.val⟫ = 0 := by simp [a,real_inner_smul_right,hu]
  have za : height a = 0 := (pole_height a).symm.trans ha
  have inv (y : unitSphere d) : height (flipPt a y)^2 = height y^2 := by
    rw [← pole_height,← pole_height y]
    exact congrArg (· ^ 2) (mirror_transverse ha y)
  have eq : mirror a = (ℝ ∙ u)ᗮ.reflection := by
    unfold mirror
    change (ℝ ∙ (‖u‖⁻¹ • u))ᗮ.reflection = _
    simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr q)))]
  rw [← eq]
  rcases mirror_order_trichotomy hd reg m b p a (.inr inv) with h|h|h
  · exact h x
  · exact (no ⟨_,by rw [← pole_height]; simp [TiltedSphere.axisHeight,oppositePole,inner_neg_right,ha],h⟩).elim
  exact (no ⟨a,za,h⟩).elim
end

section
open Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {g : ambientSpace d → ℝ} {v : SobolevPair d}
lemma pole_flip (x : unitSphere d) : height (flipPt (pole d) x)^2 = height x^2 := by
  rw [← pole_height,← pole_height x]
  exact (congrArg (· ^ 2) (mirror_axis (pole d) x)).trans (neg_sq _)

lemma pole_min (m : isMinimizer k v) : isMinimizer k (rotated (mirror (pole d)) v) := by
  let a := pole d
  have n : mirror a a.val = -a.val := reflection_orthogonalComplement_singleton_eq_neg _
  have j : functional k (rotated (mirror a) v) = functional k v := by
    have e : axisMoment v.1 (act (mirror a) a) = axisMoment v.1 a := by
      simp only [axisMoment,TiltedSphere.axisHeight,act,n,inner_neg_left,neg_sq]
    rw [functional_rotated,e,sub_self,mul_zero,add_zero]
  exact ⟨rotated_admissible m _,fun u h => j.le.trans (m.2 u h)⟩

lemma exists_north_ordered_minimizer (hd : 0 < d) (hk : 0 < k) (reg : minimizerRegularity d k) (m : isMinimizer k v)
    (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val) (a : unitSphere d) (ha : height a = 0)
    (s : prefersSide g a) :
    ∃ (u : ambientSpace d → ℝ) (G : unitSphere d → ambientSpace d), isMinimizer k (TiltedSphere.restrictToSphere u,G) ∧
      classicalSolution (potential k (functional k v)) u ∧ prefersSide u a ∧ prefersSide u (pole d) := by
  obtain ⟨G,mg,_,_⟩ := abs_min (weak_gradient_modulus hd) m b
  have e : classicalSolution (potential k (functional k v)) g := ⟨b.1,p,b.2.2.2.2⟩
  rcases mirror_order hd reg m b p (pole d) (.inr pole_flip) with h|h|h
  · exact (minimizer_not_even hd hk reg m b p (fun x => (mirror_eq_of_half_sphere_eq _ h x).symm)).elim
  · let R := mirror (pole d)
    refine ⟨g ∘ R,(rotated R (TiltedSphere.restrictToSphere g,G)).2,pole_min mg,
      e.map R pole_flip,?_,?_⟩
    · intro x hx
      have l : ⟪a.val,(pole d).val⟫ = 0 := by
        rw [real_inner_comm]; exact (pole_height a).trans ha
      simp only [Function.comp_apply,R,commute_mirror l]
      exact s (act R x) (by rw [mirror_transverse l]; exact hx)
    intro x hx
    change g (flipPt (pole d) (flipPt (pole d) x)).val < g (mirror (pole d) x.val)
    rw [flip_twice]
    exact h x hx
  exact ⟨g,G,mg,e,s,h⟩
end

section
variable {d : ℕ} {k : ℝ}

theorem order_regular (hd : 0 < d) (hk : 0 ≤ k) (reg : minimizerRegularity d k) :
    orderAlternative d k := by
  intro v g m b p n
  rcases hk.eq_or_lt with h|h
  · subst k
    exact (n (zero_axis hd reg m b p)).elim
  obtain ⟨a,ha,s⟩ := transverse_order hd reg m b p n
  obtain ⟨u,G,mu,e,l,r⟩ := exists_north_ordered_minimizer hd h reg m b p a ha s
  have c : Continuous (TiltedSphere.restrictToSphere u) := e.1.continuous.comp continuous_subtype_val
  exact ⟨h,a,u,ha,e,l,fun x hx => r x (by rw [pole_height]; exact hx),
    _,_,rotation_bound mu c a ha⟩
end

end TiltedSphere
