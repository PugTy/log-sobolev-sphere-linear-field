import TiltedSphere.Analysis.GapTests
import TiltedSphere.Main.TheoremOne

/-! Minimize the penalized quadratic form. Transfer strict coercivity to the tilted measure. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.Gap
variable {d : ℕ} {u v : SobolevPair d} {k : ℝ}

def penaltyScale (d : ℕ) (k : ℝ) := ((d:ℝ)+1)/partitionFunction d k
def gapPotential (k : ℝ) (f : unitSphere d → ℝ) := ∫ x, quadraticPotential d k (height x)*f x^2 ∂sigma d
def extra (k : ℝ) (f : unitSphere d → ℝ) := gapPotential k f + penaltyScale d k*(exponentialMoment k f 0)^2
def penalizedEnergy (k : ℝ) (v : SobolevPair d) := dirichletEnergy v.2 + extra k v.1
def minimizesForm (k : ℝ) (v : SobolevPair d) := v ∈ admissible d ∧ ∀ u ∈ admissible d, penalizedEnergy k v ≤ penalizedEnergy k u
lemma vc (d : ℕ) (k : ℝ) : Continuous (fun x : unitSphere d => quadraticPotential d k (height x)) := by unfold quadraticPotential height; fun_prop

lemma extra_limit {q : ℝ} (p : 2 < q) (k : ℝ) {u : ℕ → unitSphere d → ℝ} {f : unitSphere d → ℝ}
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) (sigma d)) (h : MemLp f (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |u i x - f x| ^ q ∂sigma d) atTop (𝓝 0)) :
    Tendsto (fun i => extra k (u i)) atTop (𝓝 (extra k f)) := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn (vc d k).continuousOn
  have bp : 0 ≤ B := (norm_nonneg _).trans (b (pole d) trivial)
  have m : Tendsto (fun i => exponentialMoment k (u i) 0) atTop (𝓝 (exponentialMoment k f 0)) := by
    simpa only [exponentialMoment,mul_comm (w _ _ _)] using (scalar_tests p hu h t).2 _ (wc k 0)
  refine Tendsto.add ?_ ((m.pow 2).const_mul (penaltyScale d k))
  apply power_continuous (A:=B) (by linarith : 0 < q) bp (fun x y => quadraticPotential d k (height x)*y^2)
    (fun _ => by fun_prop) (fun _ a => (vc d k).aestronglyMeasurable.mul (a.pow 2)) _ hu h t
  intro x y
  rw [norm_mul,Real.norm_eq_abs (y^2),abs_of_nonneg (sq_nonneg _)]
  have l : y^2 ≤ 1+|y|^q := by
    rcases le_total 1 |y| with a|a
    · have j := Real.rpow_le_rpow_of_exponent_le a p.le
      rw [Real.rpow_two,sq_abs] at j
      linarith
    nlinarith [sq_abs y,abs_nonneg y,Real.rpow_nonneg (abs_nonneg y) q]
  exact (mul_le_mul (b x trivial) l (sq_nonneg _) bp).trans (by exact le_of_eq (by ring))

theorem minimum_exists (hd : 0 < d) (k : ℝ) : ∃ v : SobolevPair d, minimizesForm k v := by
  obtain ⟨q,a,b,p,s,_,_,_⟩ := perturbation_estimates hd k
  have mem := (moment_of_scalar p (scalar_of_tail p (zonal_tail hd q p s))).1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (vc d k).continuousOn
  have ne : (admissible d).Nonempty := by
    refine ⟨(_, _),smooth_weak_gradient d (fun _ => 1) contDiff_const,?_⟩
    simp
  have base (f G) (h : @isWeakGradient d f G) (m : mass f = 1) : 1*dirichletEnergy G-B ≤ dirichletEnergy G + extra k f := by
    have e : (∫ x, -B*f x^2 ∂sigma d) ≤ gapPotential k f := by
      exact integral_mono (h.1.integrable_sq.const_mul _) (integrable_mul_continuous h.1.integrable_sq (vc d k))
        fun x => mul_le_mul_of_nonneg_right (abs_le.mp (by simpa using hB x trivial)).1 (sq_nonneg _)
    unfold mass at m
    rw [integral_const_mul,m,mul_one] at e
    have l : 0 ≤ penaltyScale d k := div_nonneg (by positivity) (partition_function_pos _ _).le
    unfold extra
    linarith [mul_nonneg l (sq_nonneg (exponentialMoment k f 0))]
  obtain ⟨f,G,h,n,m⟩ := direct_of_rellich ne (rellich_compactness hd) q (extra k) 1 B p s zero_lt_one
    base (fun u quadraticPotential v F C hu hv t => extra_limit p k (fun i => mem _ _ (hu i).1) (mem _ _ hv) t)
  exact ⟨(f,G),⟨h,n⟩,fun w hw => m _ _ hw.1 hw.2⟩

lemma scale_q (k s : ℝ) (u : SobolevPair d) : penalizedEnergy k (rescale s u) = s^2*penalizedEnergy k u := by
  unfold penalizedEnergy extra gapPotential exponentialMoment dirichletEnergy
  simp only [rescale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_left_comm (quadraticPotential _ _ _) (s^2),mul_left_comm (w _ _ _) s,integral_const_mul]
  ring

lemma cone (m : minimizesForm k v) (h : isWeakGradient u.1 u.2) (p : 0 < mass u.1) :
    penalizedEnergy k v * mass u.1 ≤ penalizedEnergy k u := by
  have a := m.2 _ (unit_mass h (Real.sqrt_pos.mpr p).ne' (Real.sq_sqrt p.le).symm)
  rw [scale_q, inv_pow,Real.sq_sqrt p.le,← div_eq_inv_mul,le_div_iff₀ p] at a
  exact a

lemma mean_line (k : ℝ) {f g : unitSphere d → ℝ} (hf : Integrable f (sigma d)) (hg : Integrable g (sigma d)) :
    HasDerivAt (fun t => exponentialMoment k (fun x => f x+t*g x) 0) (exponentialMoment k g 0) 0 := by
  have b (t : ℝ) : exponentialMoment k (fun x => f x+t*g x) 0 = exponentialMoment k f 0+t*exponentialMoment k g 0 := by
    unfold exponentialMoment
    simp_rw [mul_add,mul_left_comm (w _ _ _) t]
    rw [integral_add (integrable_mul_continuous hf (wc _ _)) ((integrable_mul_continuous hg (wc _ _)).const_mul _),
      integral_const_mul]
  simp_rw [b]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (exponentialMoment k g 0)).const_add (exponentialMoment k f 0))

lemma stationary (m : minimizesForm k u) {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪u.2 x,tangentGradient φ x⟫ ∂sigma d) +
      (∫ x, quadraticPotential d k (height x)*(u.1 x*φ x.val) ∂sigma d) +
      penaltyScale d k*exponentialMoment k u.1 0*exponentialMoment k (restrictToSphere φ) 0 =
      penalizedEnergy k u * (∫ x, u.1 x*φ x.val ∂sigma d) := by
  let g := restrictToSphere φ
  let v := fun t : ℝ => ((fun x => u.1 x+t*g x),fun x => u.2 x+t • tangentGradient φ x)
  let N := fun t => mass (v t).1
  let L := fun t => penalizedEnergy k (v t)-penalizedEnergy k u*N t
  have a : v 0 = u := by simp [v]
  have n : N 0 = 1 := by unfold N; rw [a]; exact m.1.2
  have h := smooth_weak_gradient d φ p
  have r := has_deriv_at_mass m.1.1.1 h.1
  have c : ContinuousAt N 0 := r.continuousAt
  have l : IsLocalMin L 0 := by
    have height : L 0 = 0 := by simp [L,a,n]
    filter_upwards [c.eventually (lt_mem_nhds (show 0 < N 0 by rw [n]; norm_num))] with t ht
    rw [height]
    exact sub_nonneg.mpr (cone (u:=v t) m (m.1.1.linear h t) ht)
  have e := has_deriv_at_energy m.1.1.2.1 h.2.1
  have j := has_deriv_at_weighted_square m.1.1.1 h.1 (vc d k)
  have b := mean_line k (m.1.1.1.integrable (by norm_num)) (h.1.integrable (by norm_num))
  have t := l.hasDerivAt_eq_zero ((e.add (j.add ((b.pow 2).const_mul (penaltyScale d k)))).sub
    (r.const_mul (penalizedEnergy k u)))
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,add_zero,restrictToSphere] at t ⊢
  linarith
end Spectral.Gap
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.Gap
variable {d : ℕ} {u : SobolevPair d} {k : ℝ}

lemma ground (h : isWeakGradient u.1 u.2) (k : ℝ) :
    (∫ x, ⟪u.2 x,tangentGradient (exponentialMode 1 (k/2)) x⟫ ∂sigma d) =
      -(∫ x, quadraticPotential d k (height x)*(u.1 x*exponentialMode 1 (k/2) x.val) ∂sigma d) := by
  let φ : ambientSpace d → ℝ := exponentialMode 1 (k/2)
  trans k/2*(∫ x, φ x.val * ⟪u.2 x,(pole d).val⟫ ∂sigma d)
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.2.2.1] with x hx
    rw [wave_grad,real_inner_smul_right,inner_sub_right,real_inner_smul_right,hx]
    unfold φ
    ring
  unfold φ
  rw [h.2.2.2 _ _ (cont_diff_wave _ _),← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_grad,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (pole d).property,
    real_inner_comm (pole d).val x.val,show ⟪(pole d).val,x.val⟫ = height x from pole_height x]
  unfold quadraticPotential
  ring

lemma w_zero (k : ℝ) (x : unitSphere d) : w k 0 x = exponentialMode 1 (k/2) x.val := by
  simp [w,exponentialMode,height]; left; ring

lemma ground_mass (d : ℕ) (k : ℝ) :
    exponentialMoment k (restrictToSphere (exponentialMode 1 (k/2)) : unitSphere d → ℝ) 0 = partitionFunction d k := by
  unfold exponentialMoment partitionFunction
  apply integral_congr_ae
  filter_upwards with x
  rw [w_zero,restrictToSphere,← sq,wave_sq]
  simp

lemma centered (m : minimizesForm k u) (l : penalizedEnergy k u ≤ d) : exponentialMoment k u.1 0 = 0 := by
  have t := stationary m (cont_diff_wave 1 (k/2))
  have b : (∫ x, u.1 x*exponentialMode 1 (k/2) x.val ∂sigma d) = exponentialMoment k u.1 0 := by
    unfold exponentialMoment
    simp_rw [w_zero,mul_comm (u.1 _) _]
  rw [ground m.1.1,neg_add_cancel,zero_add,b,ground_mass,mul_right_comm,
    penaltyScale,div_mul_cancel₀ _ (partition_function_pos _ _).ne'] at t
  exact (mul_eq_zero.mp (show ((d:ℝ)+1-penalizedEnergy k u)*exponentialMoment k u.1 0 = 0 by linarith)).resolve_left
    (by linarith)

lemma strict (hd : 0 < d) (hk : k ≠ 0) (m : minimizesForm k u) : d < penalizedEnergy k u := by
  by_contra! l
  have j := centered m l
  have e : eigenEquation k (penalizedEnergy k u) u.1 u.2 := by
    intro φ p
    have a := stationary m p
    rw [j,mul_zero,zero_mul,add_zero] at a
    have i : Integrable (fun x => u.1 x*φ x.val) (sigma d) :=
      m.1.1.1.integrable_mul (test_lp (p.continuous.comp continuous_subtype_val))
    rw [eq_sub_of_add_eq a,← integral_const_mul,← integral_sub (i.const_mul _) (integrable_mul_continuous i (vc d k))]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have height := no_eigen hd hk l m.1.1 e j
  have n := m.1.2
  have b : (∫ x, u.1 x ^ 2 ∂sigma d) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [height] with x hx
    simp [hx]
  exact zero_ne_one (b.symm.trans n)
end Spectral.Gap
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral
namespace Gap
variable {d : ℕ} {u : SobolevPair d} {k b : ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma represent (k : ℝ) (h : isWeakGradient f G) (p : 0 < weightedMass k f) :
    ∃ b : ℝ, 0 < b ∧ ∃ v ∈ admissible d, (unwind k b v).1 = f ∧ b^2/partitionFunction d k = weightedMass k f := by
  let g := fun x => f x * exponentialMode 1 (k/2) x.val
  let U := fun x => exponentialMode 1 (k/2) x.val • G x + f x • tangentGradient (exponentialMode 1 (k/2)) x
  have l : isWeakGradient g U := h.times (cont_diff_wave 1 (k/2))
  have e : mass g = partitionFunction d k * weightedMass k f := by
    unfold mass weightedMass
    rw [integral_tilted_law,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold g
    rw [mul_pow,wave_sq]
    have z0 := partition_function_pos d k
    field_simp
  have q : 0 < mass g := e.symm ▸ mul_pos (partition_function_pos _ _) p
  let b := Real.sqrt (mass g)
  have bp : 0 < b := Real.sqrt_pos.mpr q
  have sq : b^2 = mass g := Real.sq_sqrt q.le
  refine ⟨b,bp,rescale b⁻¹ (g,U),unit_mass l bp.ne' sq.symm,?_,?_⟩
  · funext x
    simp only [unwind,rescale,g,exponentialMode,neg_div,neg_mul,Real.exp_neg]
    field_simp
  rw [sq,e,mul_div_cancel_left₀ _ (partition_function_pos _ _).ne']

lemma mean_unwind (k b : ℝ) (u : SobolevPair d) :
    (∫ x, (unwind k b u).1 x ∂tiltedLaw d k) = b/partitionFunction d k*exponentialMoment k u.1 0 := by
  unfold exponentialMoment
  rw [integral_tilted_law,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [w_zero]
  simp only [unwind,exponentialMode,height]
  rw [show k*x.val 0=k/2*x.val 0+k/2*x.val 0 by ring,Real.exp_add,
    neg_div,neg_mul,Real.exp_neg]
  have z0 := partition_function_pos d k
  field_simp

lemma potential_eq (k : ℝ) (m : u ∈ admissible d) :
    gapPotential k u.1 = k^2/4*(1-∫ x, height x^2*u.1 x^2 ∂sigma d) -
      k*d/2*(∫ x, height x*u.1 x^2 ∂sigma d) := by
  have i := m.1.1.integrable_sq
  have j := height_integrable m.1 1
  simp only [pow_one] at j
  have l := height_integrable m.1 2
  unfold gapPotential
  rw [← m.2,← integral_sub i l,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((show Integrable (fun x => u.1 x^2-height x^2*u.1 x^2) (sigma d) from i.sub l).const_mul _)
      (j.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold quadraticPotential
  ring

lemma energy_unwind (hd : 0 < d) (k b : ℝ) (m : u ∈ admissible d) :
    weightedEnergy k (unwind k b u).2 = b^2/partitionFunction d k*(dirichletEnergy u.2 + gapPotential k u.1) := by
  unfold weightedEnergy
  rw [unw_energy hd k b m,potential_eq k m]
  ring

lemma energy_transfer (k b : ℝ) (u : SobolevPair d) (m : u ∈ admissible d) (h : isWeakGradient f G)
    (e : (unwind k b u).1 = f) : weightedEnergy k G = weightedEnergy k (unwind k b u).2 := by
  have j := isWeakGradient.unique h (m.1.times (cont_diff_wave b (-k/2))) (ae_of_all _ (congrFun e.symm))
  unfold weightedEnergy
  rw [integral_tilted_law,integral_tilted_law]
  apply integral_congr_ae
  filter_upwards [j] with x hx
  rw [hx]
  rfl
end Gap

open Gap in
theorem strict_spectral_gap {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : k ≠ 0) : spectralGap d k := by
  obtain ⟨u,m⟩ := minimum_exists hd k
  refine ⟨Gap.penalizedEnergy k u,strict hd hk m,?_⟩
  intro f G h j
  have n : 0 ≤ weightedMass k f := integral_nonneg fun _ => sq_nonneg _
  rcases n.eq_or_lt with l|p
  · rw [← l,mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨b,bp,v,hv,e,a⟩ := represent k h p
  rw [← e,mean_unwind] at j
  have height := (mul_eq_zero.mp j).resolve_left (div_pos bp (partition_function_pos _ _)).ne'
  have r := m.2 v hv
  unfold Gap.penalizedEnergy extra at r
  rw [height] at r
  rw [energy_transfer k b v hv h e,energy_unwind hd k b hv,a,mul_comm]
  apply mul_le_mul_of_nonneg_left _ p.le
  simpa [Gap.penalizedEnergy,extra] using r
end Spectral
end

end TiltedSphere
