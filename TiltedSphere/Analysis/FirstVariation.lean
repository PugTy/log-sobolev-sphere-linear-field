import TiltedSphere.Analysis.ChangeOfMeasure

/-! Differentiate the normalized functional along smooth test directions. Derive the weak Poisson equation for the absolute value of a minimizer. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology

variable {d : ℕ} {f g : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
def entropySlope (u : ℝ) := 4*(u*Real.log u)+2*u

lemma has_deriv_at_entropy_integrand (u : ℝ) :
    HasDerivAt (fun t => t^2 * Real.log (t^2)) (entropySlope u) u := by
  by_cases a : u = 0
  · subst u
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have l := (Real.continuous_mul_log.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    have r := l.const_mul 2
    simp only [entropySlope,Real.log_zero,mul_zero,add_zero] at r ⊢
    refine r.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e : t ≠ 0 := ht
    simp [Real.log_pow]
    field_simp
  have p := (Real.hasDerivAt_mul_log (pow_ne_zero 2 a)).comp (h:=fun y => y^2) u ((hasDerivAt_id' u).pow 2)
  exact p.congr_deriv (by rw [Real.log_pow]; unfold entropySlope; norm_num; ring)

lemma log_growth_bound (u : ℝ) : |u*Real.log u| ≤ 1+u^2 := by
  by_cases a : u = 0
  · simp [a]
  have p := abs_pos.mpr a
  have y := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) p.le
  have z := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos p) p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne'] at z
  rw [abs_mul,← Real.log_abs]
  all_goals
    rw [← abs_of_nonneg (abs_nonneg u),← abs_mul,abs_abs,abs_le]
    constructor <;> nlinarith [sq_abs u]

lemma slope_bound (u v t B : ℝ) (p : |v| ≤ B) (q : |t| < 1) :
    ‖entropySlope (u+t*v)*v‖ ≤ (6+12*B^2+12*u^2)*B := by
  have e : |t*v| ≤ B := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) q.le).trans p
  have a : (t*v)^2 ≤ B^2 := by nlinarith [sq_abs (t*v),abs_nonneg (t*v)]
  have l : (u+t*v)^2 ≤ 2*u^2+2*B^2 := by nlinarith [sq_nonneg (u-t*v)]
  rw [Real.norm_eq_abs,abs_mul]
  refine mul_le_mul ?_ p (abs_nonneg _) (by positivity)
  unfold entropySlope
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [log_growth_bound (u+t*v),sq_abs (u+t*v),sq_nonneg (|u+t*v|-1)]

lemma ent_integral (hd : 0 < d) (h : isWeakGradient f G) (c : Continuous g) :
    HasDerivAt (fun t : ℝ => ∫ x, (f x+t*g x)^2 * Real.log ((f x+t*g x)^2) ∂sigma d)
      (∫ x, entropySlope (f x)*g x ∂sigma d) 0 := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  let u := fun t x => f x+t*g x
  let F := fun t x => (u t x)^2 * Real.log ((u t x)^2)
  let D := fun t x => entropySlope (u t x)*g x
  have m (t) : AEStronglyMeasurable (u t) (sigma d) :=
    h.1.1.add (aestronglyMeasurable_const.mul c.aestronglyMeasurable)
  have i : Integrable (F 0) (sigma d) := by simpa [F,u] using log_int hd h
  have j : AEStronglyMeasurable (D 0) (sigma d) := by
    have sc : Continuous entropySlope := (continuous_const.mul Real.continuous_mul_log).add
      (continuous_const.mul continuous_id)
    exact (sc.comp_aestronglyMeasurable (m _)).mul c.aestronglyMeasurable
  have k : Integrable (fun x => (6+12*B^2+12*f x^2)*B) (sigma d) :=
    ((integrable_const (6+12*B^2)).add (h.1.integrable_sq.const_mul 12)).mul_const B
  have l := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => Real.continuous_mul_log.comp_aestronglyMeasurable ((m t).pow 2))
    i j (ae_of_all _ fun x t ht => slope_bound _ _ _ B
      (by simpa using b x trivial) (by simpa [Metric.mem_ball] using ht)) k
    (ae_of_all _ fun x t _ => (has_deriv_at_entropy_integrand (u t x)).comp (h:=fun s => f x+s*g x) t
      (((hasDerivAt_id' t).mul_const (g x)).const_add (f x)) |>.congr_deriv (by simp [D,u]))).2
  simpa only [D,u,F,zero_mul,add_zero] using l
end

section
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma has_deriv_at_energy {G V : unitSphere d → ambientSpace d} (h : MemLp G 2 (sigma d)) (j : MemLp V 2 (sigma d)) :
    HasDerivAt (fun t : ℝ => dirichletEnergy (fun x => G x+t • V x))
      (2*(∫ x, ⟪G x,V x⟫ ∂sigma d)) 0 := by
  have e (t : ℝ) : dirichletEnergy (fun x => G x+t • V x) = ‖h.toLp G + t • j.toLp V‖^2 := by
    change dirichletEnergy (G + t • V) = _
    rw [← field_energy (h.add (j.const_smul t)),MemLp.toLp_add h (j.const_smul t),MemLp.toLp_const_smul t j]
  simp_rw [e]
  simpa only [zero_smul,one_smul,add_zero,pair_integral] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (j.toLp V)).const_add (h.toLp G)).norm_sq

lemma integrable_mul_continuous {u w : unitSphere d → ℝ} (h : Integrable u (sigma d)) (c : Continuous w) :
    Integrable (fun x => w x*u x) (sigma d) := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact h.bdd_mul c.aestronglyMeasurable (ae_of_all _ fun x => b x trivial)

lemma has_deriv_at_weighted_square {f g w : unitSphere d → ℝ} (h : MemLp f 2 (sigma d)) (j : MemLp g 2 (sigma d))
    (c : Continuous w) :
    HasDerivAt (fun t : ℝ => ∫ x, w x * (f x+t*g x)^2 ∂sigma d)
      (2*(∫ x, w x * (f x*g x) ∂sigma d)) 0 := by
  have a := integrable_mul_continuous h.integrable_sq c
  have b := integrable_mul_continuous (show Integrable (fun x => f x*g x) (sigma d) from h.integrable_mul j) c
  have l := integrable_mul_continuous j.integrable_sq c
  have e (t : ℝ) : (∫ x, w x * (f x+t*g x)^2 ∂sigma d) =
      (∫ x, w x*f x^2 ∂sigma d) + t*(2*(∫ x, w x*(f x*g x) ∂sigma d) +
      t*(∫ x, w x*g x^2 ∂sigma d)) := by
    rw [← integral_const_mul 2,← integral_const_mul t (fun x => w x*g x^2)]
    rw [← integral_add (b.const_mul 2) (l.const_mul t),
      ← integral_const_mul t,← integral_add a (by
        exact (show Integrable (fun x => 2*(w x*(f x*g x))+t*(w x*g x^2)) (sigma d)
          from (b.const_mul _).add (l.const_mul _)).const_mul t)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  simp_rw [e]
  have r := hasDerivAt_id' (0:ℝ)
  simpa using (r.mul ((r.mul_const (∫ x, w x*g x^2 ∂sigma d)).const_add
    (2*(∫ x, w x*(f x*g x) ∂sigma d)))).const_add (∫ x, w x*f x^2 ∂sigma d)

lemma has_deriv_at_mass {f g : unitSphere d → ℝ} (h : MemLp f 2 (sigma d)) (j : MemLp g 2 (sigma d)) :
    HasDerivAt (fun t : ℝ => mass (fun x => f x+t*g x))
      (2*(∫ x, f x*g x ∂sigma d)) 0 := by
  simpa only [one_mul,mass] using has_deriv_at_weighted_square h j (continuous_const (y:=(1:ℝ)))
end

section
open MeasureTheory

variable {d : ℕ} {u v : SobolevPair d} {k : ℝ}

lemma positive_min (hd : 0 < d) (m : isMinimizer k v) :
    ∃ G, isMinimizer k ((fun x => |v.1 x|),G) ∧
      functional k ((fun x => |v.1 x|),G) = functional k v := by
  let G := fun x => polarity (v.1 x) • v.2 x
  have g : isWeakGradient (fun x => |v.1 x|) G := weak_gradient_modulus hd _ _ m.1.1
  let w : SobolevPair d := ((fun x => |v.1 x|),G)
  have a : w ∈ admissible d := ⟨g,by simpa [w,sq_abs] using m.1.2⟩
  have e : dirichletEnergy G ≤ dirichletEnergy v.2 := by
    refine integral_mono g.2.1.norm.integrable_sq m.1.1.2.1.norm.integrable_sq ?_
    intro x
    dsimp only [G,polarity]
    split_ifs <;> simp
  have l : functional k w ≤ functional k v := by
    unfold functional perturbation
    simp only [w,sq_abs]
    exact add_le_add_left e _
  exact ⟨G,⟨a,fun z hz => l.trans (m.2 z hz)⟩,le_antisymm l (m.2 w a)⟩

lemma functional_rescale (hd : 0 < d) (k : ℝ) (h : isWeakGradient u.1 u.2) {s : ℝ} (p : s ≠ 0) :
    functional k (rescale s u) = s^2*(functional k u-d/2*Real.log (s^2)*mass u.1) := by
  have e : (∫ x, (s*u.1 x)^2*Real.log ((s*u.1 x)^2) ∂sigma d) =
      s^2*((∫ x, u.1 x^2*Real.log (u.1 x^2) ∂sigma d)+Real.log (s^2)*mass u.1) := by
    unfold mass
    rw [← integral_const_mul,← integral_add (log_int hd h) (h.1.integrable_sq.const_mul _),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases q : u.1 x = 0
    · simp [q]
    rw [mul_pow,Real.log_mul (pow_ne_zero _ p) (pow_ne_zero _ q)]
    ring
  unfold functional dirichletEnergy perturbation
  simp only [rescale,norm_smul,Real.norm_eq_abs]
  rw [e]
  simp_rw [mul_pow,sq_abs,mul_left_comm (height _ ^2) (s^2)]
  rw [integral_const_mul,integral_const_mul]
  ring

lemma cone_min (hd : 0 < d) (m : isMinimizer k v) (h : isWeakGradient u.1 u.2)
    (p : 0 < mass u.1) :
    functional k v * mass u.1 ≤ functional k u + d/2*(mass u.1 * Real.log (mass u.1)) := by
  have q := Real.sqrt_pos.mpr p
  have a := m.2 _ (unit_mass h q.ne' (Real.sq_sqrt p.le).symm)
  change functional k v ≤ functional k (rescale _ u) at a
  rw [functional_rescale hd k h (inv_ne_zero q.ne'),inv_pow,Real.sq_sqrt p.le,Real.log_inv,
    ← div_eq_inv_mul,le_div_iff₀ p] at a
  linarith
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {u : SobolevPair d} {k : ℝ}

lemma minimizer_stationary (hd : 0 < d) (m : isMinimizer k u) {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪u.2 x,tangentGradient φ x⟫ ∂sigma d) =
      d/4 * (∫ x, entropySlope (u.1 x)*φ x.val ∂sigma d) +
      k^2/4 * (∫ x, height x^2 * (u.1 x*φ x.val) ∂sigma d) +
      (functional k u-d/2) * (∫ x, u.1 x*φ x.val ∂sigma d) := by
  let g := TiltedSphere.restrictToSphere φ
  let w := fun t : ℝ => ((fun x => u.1 x+t*g x),fun x => u.2 x+t • tangentGradient φ x)
  let N := fun t => mass (w t).1
  let L := fun t => functional k (w t)+d/2*(N t*Real.log (N t))-functional k u*N t
  have a : w 0 = u := by simp [w]
  have n : N 0 = 1 := by unfold N; rw [a]; exact m.1.2
  have h := smooth_weak_gradient d φ p
  have r := has_deriv_at_mass m.1.1.1 h.1
  have c : ContinuousAt N 0 := r.continuousAt
  have l : IsLocalMin L 0 := by
    have z : L 0 = 0 := by simp [L,a,n]
    filter_upwards [c.eventually (lt_mem_nhds (show 0 < N 0 by rw [n]; norm_num))] with t ht
    rw [z]
    exact sub_nonneg.mpr (cone_min (u:=w t) hd m (m.1.1.linear h t) ht)
  have e := has_deriv_at_energy m.1.1.2.1 h.2.1
  have j := has_deriv_at_weighted_square m.1.1.1 h.1 (show Continuous (fun x : unitSphere d => height x^2) by unfold height; fun_prop)
  have b := ent_integral hd m.1.1 (show Continuous g from p.continuous.comp continuous_subtype_val)
  have q : N 0 ≠ 0 := by rw [n]; norm_num
  have v := r.mul (r.log q)
  have t := l.hasDerivAt_eq_zero (((e.add ((b.const_mul (-(d:ℝ)/2)).sub
    (j.const_mul (k^2/4)))).add (v.const_mul ((d:ℝ)/2))).sub (r.const_mul (functional k u)))
  change (2 * _ + (_ - _) + (d:ℝ)/2 * (_ * Real.log (N 0) + N 0 * (_ / N 0)) - _ = 0) at t
  rw [n,Real.log_one] at t
  simp only [g,TiltedSphere.restrictToSphere] at t
  linarith
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {u : SobolevPair d} {k : ℝ}

lemma integrable_log_term (h : isWeakGradient u.1 u.2) :
    Integrable (fun x => u.1 x*Real.log (u.1 x)) (sigma d) :=
  ((integrable_const (1:ℝ)).add h.1.integrable_sq).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable h.1.1)
    (ae_of_all _ fun _ => log_growth_bound _)

lemma minimizer_weak_poisson (hd : 0 < d) (m : isMinimizer k u) :
    weakPoisson u.1 u.2 (source k u u.1) := by
  have i := integrable_log_term (u:=u) m.1.1
  have j := m.1.1.1.integrable (by norm_num)
  have c : Continuous (potential (d:=d) k (functional k u)) := by unfold potential height; fun_prop
  refine ⟨m.1.1,((i.const_mul (d:ℝ)).add (integrable_mul_continuous j c)).neg,?_⟩
  intro φ p
  have b : Continuous (TiltedSphere.restrictToSphere φ) := p.continuous.comp continuous_subtype_val
  have l : Integrable (fun x => entropySlope (u.1 x)*φ x.val) (sigma d) := by
    simp_rw [mul_comm (entropySlope _)]
    exact integrable_mul_continuous (show Integrable (fun x => entropySlope (u.1 x)) (sigma d)
      from (i.const_mul 4).add (j.const_mul 2)) b
  have a : Integrable (fun x => u.1 x*φ x.val) (sigma d) :=
    m.1.1.1.integrable_mul (test_lp b)
  have q := integrable_mul_continuous a (show Continuous (fun x : unitSphere d => height x^2) by unfold height; fun_prop)
  have r := l.const_mul ((d:ℝ)/4)
  have s := q.const_mul (k^2/4)
  rw [minimizer_stationary hd m p,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add r s,← integral_add (by exact r.add s) (a.const_mul _),← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  unfold source potential entropySlope
  ring
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ} {v : SobolevPair d}

theorem modulus_equation (hd : 0 < d) (m : isMinimizer k v) :
    weakPoisson (fun x => |v.1 x|) (fun x => polarity (v.1 x) • v.2 x)
      (source k v (fun x => |v.1 x|)) := by
  obtain ⟨G,a,e⟩ := positive_min hd m
  have p := minimizer_weak_poisson hd a
  unfold source at p ⊢
  rw [e] at p
  have h := weak_gradient_modulus hd _ _ m.1.1
  have j := isWeakGradient.unique h p.1 (Filter.EventuallyEq.rfl)
  refine ⟨h,p.2.1,fun φ c => Eq.trans ?_ (p.2.2 φ c)⟩
  apply integral_congr_ae
  filter_upwards [j] with x hx
  rw [hx]

theorem first_variation (hd : 0 < d) (k : ℝ) : firstVariation d k := by
  intro v m
  exact ⟨_,modulus_equation hd m⟩
end

end TiltedSphere
