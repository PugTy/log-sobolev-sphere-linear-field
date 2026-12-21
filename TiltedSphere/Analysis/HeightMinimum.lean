import TiltedSphere.Symmetry.HeightMirrors
import TiltedSphere.Basic.HeightField
import TiltedSphere.Analysis.Minimizers

/-! Obtain a regular minimizer after changing the reference measure. Apply reflection and rotation to classify its dependence on height. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {u v : SobolevPair d} {ρ : ℝ} {B : ℝ → ℝ}
def fieldSource (ρ : ℝ) (B : ℝ → ℝ) (v : SobolevPair d) (f : unitSphere d → ℝ) (x : unitSphere d) :=
  -(ρ*(f x*Real.log (f x))+fieldCoeff B (fieldFunctional ρ B v) x*f x)

lemma field_positive_min (hd : 0 < d) (m : fieldLeast ρ B v) :
    ∃ G, fieldLeast ρ B ((fun x => |v.1 x|),G) ∧
      fieldFunctional ρ B ((fun x => |v.1 x|),G) = fieldFunctional ρ B v := by
  let G := fun x => polarity (v.1 x) • v.2 x
  have g : isWeakGradient (fun x => |v.1 x|) G := weak_gradient_modulus hd _ _ m.1.1
  let w : SobolevPair d := ((fun x => |v.1 x|),G)
  have a : w ∈ admissible d := ⟨g,by simpa [w,sq_abs] using m.1.2⟩
  have e : dirichletEnergy G ≤ dirichletEnergy v.2 := by
    refine integral_mono g.2.1.norm.integrable_sq m.1.1.2.1.norm.integrable_sq ?_
    intro x
    dsimp only [G,polarity]
    split_ifs <;> simp
  have l : fieldFunctional ρ B w ≤ fieldFunctional ρ B v := by
    unfold fieldFunctional fieldLogMass fieldIntegral
    simp only [w,sq_abs]
    gcongr
  exact ⟨G,⟨a,fun height hz => l.trans (m.2 height hz)⟩,le_antisymm l (m.2 w a)⟩

lemma field_scale_j (hd : 0 < d) (ρ : ℝ) (B : ℝ → ℝ) (h : isWeakGradient u.1 u.2) {s : ℝ} (p : s ≠ 0) :
    fieldFunctional ρ B (rescale s u) = s^2*(fieldFunctional ρ B u-ρ/2*Real.log (s^2)*mass u.1) := by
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
  unfold fieldFunctional dirichletEnergy fieldLogMass fieldIntegral
  simp only [rescale,norm_smul,Real.norm_eq_abs]
  rw [e]
  simp_rw [mul_pow,sq_abs,mul_left_comm (B (height _)) (s^2)]
  rw [integral_const_mul,integral_const_mul]
  ring

lemma field_cone_min (hd : 0 < d) (m : fieldLeast ρ B v) (h : isWeakGradient u.1 u.2)
    (p : 0 < mass u.1) :
    fieldFunctional ρ B v * mass u.1 ≤ fieldFunctional ρ B u + ρ/2*(mass u.1 * Real.log (mass u.1)) := by
  have q := Real.sqrt_pos.mpr p
  have a := m.2 _ (unit_mass h q.ne' (Real.sq_sqrt p.le).symm)
  change fieldFunctional ρ B v ≤ fieldFunctional ρ B (rescale _ u) at a
  rw [field_scale_j hd ρ B h (inv_ne_zero q.ne'),inv_pow,Real.sq_sqrt p.le,Real.log_inv,
    ← div_eq_inv_mul,le_div_iff₀ p] at a
  linarith

lemma field_stationary (hd : 0 < d) (cb : Continuous (fun x : unitSphere d => B (height x))) (m : fieldLeast ρ B u) {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪u.2 x,tangentGradient φ x⟫ ∂sigma d) =
      ρ/4 * (∫ x, entropySlope (u.1 x)*φ x.val ∂sigma d) +
      (-1:ℝ)/4 * (∫ x, B (height x) * (u.1 x*φ x.val) ∂sigma d) +
      (fieldFunctional ρ B u-ρ/2) * (∫ x, u.1 x*φ x.val ∂sigma d) := by
  let g := restrictToSphere φ
  let w := fun t : ℝ => ((fun x => u.1 x+t*g x),fun x => u.2 x+t • tangentGradient φ x)
  let N := fun t => mass (w t).1
  let L := fun t => fieldFunctional ρ B (w t)+ρ/2*(N t*Real.log (N t))-fieldFunctional ρ B u*N t
  have a : w 0 = u := by simp [w]
  have n : N 0 = 1 := by unfold N; rw [a]; exact m.1.2
  have h := smooth_weak_gradient d φ p
  have r := has_deriv_at_mass m.1.1.1 h.1
  have c : ContinuousAt N 0 := r.continuousAt
  have l : IsLocalMin L 0 := by
    have height : L 0 = 0 := by simp [L,a,n]
    filter_upwards [c.eventually (lt_mem_nhds (show 0 < N 0 by rw [n]; norm_num))] with t ht
    rw [height]
    exact sub_nonneg.mpr (field_cone_min (u:=w t) hd m (m.1.1.linear h t) ht)
  have e := has_deriv_at_energy m.1.1.2.1 h.2.1
  have j := has_deriv_at_weighted_square m.1.1.1 h.1 cb
  have b := ent_integral hd m.1.1 (show Continuous g from p.continuous.comp continuous_subtype_val)
  have q : N 0 ≠ 0 := by rw [n]; norm_num
  have v := r.mul (r.log q)
  have t := l.hasDerivAt_eq_zero ((((e.sub (b.const_mul (ρ/2))).add
    (j.div_const 4)).add (v.const_mul (ρ/2))).sub (r.const_mul (fieldFunctional ρ B u)))
  change (2 * _ - _ + _ + ρ/2 * (_ * Real.log (N 0) + N 0 * (_ / N 0)) - _ = 0) at t
  rw [n,Real.log_one] at t
  simp only [g,restrictToSphere] at t
  linarith

lemma field_poisson (hd : 0 < d) (cb : Continuous (fun x : unitSphere d => B (height x))) (m : fieldLeast ρ B u) :
    weakPoisson u.1 u.2 (fieldSource ρ B u u.1) := by
  have i := integrable_log_term (u:=u) m.1.1
  have j := m.1.1.1.integrable (by norm_num)
  have c : Continuous (fieldCoeff (d:=d) B (fieldFunctional ρ B u)) := field_coeff_cont cb _
  refine ⟨m.1.1,((i.const_mul ρ).add (integrable_mul_continuous j c)).neg,?_⟩
  intro φ p
  have b : Continuous (restrictToSphere φ) := p.continuous.comp continuous_subtype_val
  have l : Integrable (fun x => entropySlope (u.1 x)*φ x.val) (sigma d) := by
    simp_rw [mul_comm (entropySlope _)]
    exact integrable_mul_continuous (show Integrable (fun x => entropySlope (u.1 x)) (sigma d)
      from (i.const_mul 4).add (j.const_mul 2)) b
  have a : Integrable (fun x => u.1 x*φ x.val) (sigma d) :=
    m.1.1.1.integrable_mul (test_lp b)
  have q := integrable_mul_continuous a cb
  have r := l.const_mul (ρ/4)
  have s := q.const_mul ((-1:ℝ)/4)
  rw [field_stationary hd cb m p,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add r s,← integral_add (by exact r.add s) (a.const_mul _),← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  unfold fieldSource fieldCoeff entropySlope
  ring

end HeightField
end

section
open MeasureTheory Filter

namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ}
lemma field_source_size (hr : 0 < ρ) (v : SobolevPair d) (x : unitSphere d) (u : unitSphere d → ℝ) (p : 0 ≤ u x)
    {T : ℝ} (t : 1 ≤ T) {P : ℝ} (b : ‖fieldCoeff B (fieldFunctional ρ B v) x‖ ≤ P) :
    ‖fieldSource ρ B v u x‖ ≤ ρ + (ρ*Real.log T + P)*u x + ρ/T*(u x)^2 := by
  unfold fieldSource
  rw [norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul (fieldCoeff _ _ _),Real.norm_of_nonneg p,Real.norm_of_nonneg hr.le, Real.norm_eq_abs (u x * _)]
  have l := mul_le_mul_of_nonneg_left (log_split p t) hr.le
  have e : ρ/T*(u x)^2  = ρ*((u x)^2/T) := by ring
  linarith [mul_le_mul_of_nonneg_right b p]

lemma field_avg_source (hr : 0 < ρ) (hd : 0 < d) (v : SobolevPair d)
    (u : unitSphere d → ℝ) (p : ∀ x, 0 ≤ u x) (hu : MemLp u 2 (sigma d))
    (mass : (∫ x, u x ^ 2 ∂sigma d) = 1)
    (P : ℝ) (b : ∀ x : unitSphere d, ‖fieldCoeff B (fieldFunctional ρ B v) x‖ ≤ P) (n : ℕ) (a : unitSphere d) :
    ‖capAverage (fieldSource ρ B v u) n a‖ ≤
      2*ρ + (ρ*Real.log (((n:ℝ)+1)^d) + P)*capAverage u n a := by
  let T := ((n:ℝ)+1)^d
  let A := ρ*Real.log T + P
  have t : 1 ≤ T := one_le_pow₀ (by simp)
  have j := hu.integrable (by norm_num)
  have i : Integrable (fun x => ρ + A*u x) (sigma d) :=
    (integrable_const _).add (j.const_mul A)
  have s := cap_scale_pos hd n
  have q := moment_int a i n
  have height := hu.integrable_sq
  have e : ‖moment a (fieldSource ρ B v u) n‖ ≤
      moment a (fun x => ρ + A*u x) n + ρ/T := by
    have m := integral_add q (height.const_mul (ρ/T))
    rw [integral_const_mul,mass,mul_one] at m
    unfold moment
    rw [← m]
    apply norm_integral_le_of_norm_le (q.add (height.const_mul _))
    filter_upwards with x
    simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (pow_nonneg (cap_range a x).1 n)]
    have l := mul_le_mul_of_nonneg_right (field_source_size (B:=B) hr v x u (p x) t (b x))
      (pow_nonneg (cap_range a x).1 n)
    rw [add_mul] at l
    exact l.trans (add_le_add_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (cap_range a x).1 (cap_range a x).2)) _)
  have l := mul_le_mul_of_nonneg_left e s.le
  rw [mul_add,← capAverage,avg_affine hd j] at l
  have w : capScale d n * (ρ/T) ≤ ρ := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < T),mul_comm]
    exact mul_le_mul_of_nonneg_left (cap_poly hd n) (by positivity)
  rw [capAverage,norm_mul,Real.norm_of_nonneg s.le]
  unfold A T at *
  linarith

theorem field_continuous (hd : 0 < d) (hr : 0 < ρ) (cb : Continuous (fun x : unitSphere d => B (height x))) (v : SobolevPair d)
    {G : unitSphere d → ambientSpace d} (m : fieldLeast ρ B v)
    (h : weakPoisson (fun x => |v.1 x|) G (fieldSource ρ B v (fun x => |v.1 x|))) :
    ∃ g, Continuous g ∧ (fun x => |v.1 x|) =ᵐ[sigma d] g := by
  let u := fun x => |v.1 x|
  have p : ∀ x, 0 ≤ u x := fun x => abs_nonneg _
  have j := h.1.1.integrable (by norm_num)
  have mass : (∫ x, u x ^ 2 ∂sigma d) = 1 := by simpa [u] using m.1.2
  have c : Continuous (fieldCoeff (d:=d) B (fieldFunctional ρ B v)) := field_coeff_cont cb _
  obtain ⟨P,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have pp := abs_nonneg P
  have s := ((Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)).mul_left
    (2*ρ+4*ρ*d+|P|)
  suffices ∃ g, Continuous g ∧ TendstoUniformly (capAverage u) g atTop by
    obtain ⟨g,cg,t⟩ := this
    exact ⟨g,cg,avg_identify hd j cg t⟩
  apply implicit_summable (avg_cont j) s (fun n => by positivity)
  intro n a
  rw [avg_step hd h, norm_div,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(n+d))]
  have pos : 0 ≤ capAverage u (n+1) a := mul_nonneg (cap_scale_pos hd _).le
    (integral_nonneg fun x => mul_nonneg (p x) (pow_nonneg (cap_range a x).1 _))
  apply field_rate_bound hr hd pp pos n (norm_nonneg _)
  simpa only [Nat.cast_add,Nat.cast_one] using field_avg_source (B:=B) hr hd v u p h.1.1 mass |P|
    (fun x => (b x (Set.mem_univ _)).trans (le_abs_self P)) (n+1) a
end HeightField
end

section
open MeasureTheory Real Set
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ} {u : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
lemma field_osc_coeff (d : ℕ) (c : ContDiffOn ℝ ∞ B fieldBand) (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : unitSphere d, |fieldCoeff B r x-fieldCoeff B r y| ≤ K*dist x y := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (field_slope_cont c)
  have p := (norm_nonneg _).trans (b _ (abs_le.mp (abs_height_le_one (pole d))))
  refine ⟨K/4,by positivity,?_⟩
  intro x y
  have j : |height x-height y| ≤ dist x y := by
    change _ ≤ dist x.val y.val
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x.val-y.val) 0
  have t := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    (c.differentiableOn (by simp)) b (abs_le.mp (abs_height_le_one y)) (abs_le.mp (abs_height_le_one x))
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at t
  unfold fieldCoeff
  rw [show r-B (height x)/4-(r-B (height y)/4) = -(B (height x)-B (height y))/4 by ring,
    abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [mul_le_mul_of_nonneg_left j p]

lemma field_transfer (v : SobolevPair d) {f : unitSphere d → ℝ} (e : f =ᵐ[sigma d] u)
    (h : weakPoisson f G (fieldSource ρ B v f)) : weakPoisson u G (fieldSource ρ B v u) := by
  have r : fieldSource ρ B v f =ᵐ[sigma d] fieldSource ρ B v u := by
    filter_upwards [e] with x hx
    unfold fieldSource
    rw [hx]
  have j := weak_congr e h
  refine ⟨j.1,j.2.1.congr r,?_⟩
  intro φ c
  rw [h.2.2 φ c]
  congr 1
  apply integral_congr_ae
  filter_upwards [r] with x hx
  rw [hx]

lemma field_quarter_source (hr : 0 < ρ) (cb : ContDiffOn ℝ ∞ B fieldBand) (v : SobolevPair d) (cu : Continuous u) (pu : ∀ x, 0 ≤ u x)
    {C : ℝ} (p : 0 ≤ C) (h : ∀ x y, |u x-u y| ≤ C*√(dist x y)) :
    ∃ N : ℝ, ∀ x y, |fieldSource ρ B v u x-fieldSource ρ B v u y| ≤ N * dist x y ^ ((1:ℝ)/4) := by
  obtain ⟨M,m⟩ := isCompact_univ.exists_bound_of_continuousOn cu.continuousOn
  have b (x) : u x ≤ M := by simpa [Real.norm_of_nonneg (pu x)] using m x (Set.mem_univ _)
  have mp := (pu (pole d)).trans (b _)
  have cp : Continuous (fieldCoeff (d:=d) B (fieldFunctional ρ B v)) := field_coeff_cont (field_height_cont d cb.continuousOn) _
  obtain ⟨K,kp,osc⟩ := field_osc_coeff d cb (fieldFunctional ρ B v)
  obtain ⟨P,l⟩ := isCompact_univ.exists_bound_of_continuousOn cp.continuousOn
  have pp := (norm_nonneg _).trans (l (pole d) (Set.mem_univ _))
  refine ⟨ρ*((M+1)*(2*C)+2*√C)+P*(2*C)+4*K*M,?_⟩
  intro x y
  let D := √(√(dist x y))
  have i : |u x-u y| ≤ 2*C*D := by
    exact (h x y).trans (by unfold D; nlinarith [mul_le_mul_of_nonneg_left (quarter_bound x y).2 p])
  have j := sqrt_le_sqrt (h x y)
  rw [Real.sqrt_mul p] at j
  have w := (log_osc (pu x) (pu y) (b x) (b y)).trans (add_le_add
    (mul_le_mul_of_nonneg_left i (by positivity)) (mul_le_mul_of_nonneg_left j (by norm_num)))
  let V := fieldCoeff (d:=d) B (fieldFunctional ρ B v)
  have height : |V x*(u x-u y)| ≤ P*(2*C*D) := by
    rw [abs_mul]
    exact mul_le_mul (l x (Set.mem_univ _)) i (abs_nonneg _) pp
  have q : |(V x-V y)*u y| ≤ K*(4*D)*M := by
    rw [abs_mul,abs_of_nonneg (pu y)]
    exact mul_le_mul ((osc x y).trans (mul_le_mul_of_nonneg_left
      (quarter_bound x y).1 kp)) (b y) (pu y) (by unfold D; positivity)
  have e := mul_le_mul_of_nonneg_left w hr.le
  rw [← abs_of_nonneg hr.le,← abs_mul] at e
  rw [abs_of_nonneg hr.le] at e
  rw [show (1:ℝ)/4 = (1/2)*(1/2) by norm_num,rpow_mul dist_nonneg,← sqrt_eq_rpow,← sqrt_eq_rpow]
  unfold fieldSource
  unfold V D at *
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp height).1,
    (abs_le.mp height).2,(abs_le.mp q).1,(abs_le.mp q).2]

end HeightField
end

section
open MeasureTheory Filter Topology Set

namespace HeightField
variable {d : ℕ} {ρ q : ℝ} {B : ℝ → ℝ}
def fieldPen (ρ : ℝ) (B : ℝ → ℝ) (f : unitSphere d → ℝ) := -(ρ/2)*fieldLogMass f + fieldIntegral B f/4
lemma field_cont_pen (cb : Continuous (fun x : unitSphere d => B (height x))) (p : 2 < q)
    {u : ℕ → unitSphere d → ℝ} {v : unitSphere d → ℝ}
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) (sigma d)) (hv : MemLp v (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |u i x-v x|^q ∂sigma d) atTop (𝓝 0)) :
    Tendsto (fun i => fieldPen ρ B (u i)) atTop (𝓝 (fieldPen ρ B v)) := by
  have pq : 0 < q := by linarith
  have pq2 : 0 < q-2 := by linarith
  have e := power_continuous pq (show 0 ≤ 2/(q-2) by positivity)
    (fun (_ : unitSphere d) a => a^2 * Real.log (a^2))
    (fun _ => Real.continuous_mul_log.comp (continuous_id.pow 2))
    (fun _ h => Real.continuous_mul_log.comp_aestronglyMeasurable (h.pow 2))
    (fun _ a => entropy_growth a p) hu hv t
  obtain ⟨K,b⟩ := isCompact_univ.exists_bound_of_continuousOn cb.continuousOn
  have kp := (norm_nonneg _).trans (b (pole d) trivial)
  have w := power_continuous (A:=K) pq kp (fun x : unitSphere d => fun a => B (height x)*a^2)
    (fun _ => by fun_prop) (fun _ h => cb.aestronglyMeasurable.mul (h.pow 2)) (by
      intro x a
      rw [norm_mul,Real.norm_eq_abs (a^2),abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul (b x trivial) (show a^2 ≤ 1+|a|^q from ?_) (sq_nonneg _) kp).trans_eq
        (by ring)
      rcases le_total 1 |a| with h|h
      · have j := Real.rpow_le_rpow_of_exponent_le h p.le
        rw [Real.rpow_two,sq_abs] at j
        linarith
      nlinarith [sq_abs a,abs_nonneg a,Real.rpow_nonneg (abs_nonneg a) q]) hu hv t
  exact (e.const_mul (-(ρ/2))).add (w.div_const 4)

theorem field_attain (hd : 0 < d) (hr : 0 < ρ) (cb : Continuous (fun x : unitSphere d => B (height x))) :
    ∃ v : SobolevPair d, fieldLeast ρ B v := by
  have ne : (admissible d).Nonempty := by
    refine ⟨(_, _),smooth_weak_gradient d (fun _ => 1) contDiff_const,?_⟩
    simp
  let q := 2+1/((d:ℝ)+1)
  obtain ⟨p,sub⟩ := subcritical_choice d
  obtain ⟨mem,M,m⟩ := moment_of_scalar p (scalar_of_tail p (zonal_tail hd q p sub))
  obtain ⟨A,b⟩ := absorb_sublinear_power p hr M
  obtain ⟨K,j⟩ := isCompact_univ.exists_bound_of_continuousOn cb.continuousOn
  have l (f G) (h : isWeakGradient f G) (n : (∫ x, f x^2 ∂sigma d) = 1) :
      1/2*dirichletEnergy G-(A+K/4) ≤ dirichletEnergy G + fieldPen ρ B f := by
    have e : 0 ≤ dirichletEnergy G := integral_nonneg fun x => sq_nonneg _
    have a := b (dirichletEnergy G) _ e (entropy_upper_bound p (by positivity) h.1 (mem _ _ h) n
      (m (f,G) ⟨h,n⟩))
    have i := integrable_mul_continuous h.1.integrable_sq cb
    have lo (x : unitSphere d) : -K ≤ B (height x) := (abs_le.mp (show |B (height x)| ≤ K from j x trivial)).1
    have r := integral_mono (h.1.integrable_sq.const_mul (-K)) i
      (fun x => mul_le_mul_of_nonneg_right (lo x) (sq_nonneg (f x)))
    rw [integral_const_mul,n] at r
    unfold fieldPen fieldIntegral fieldLogMass
    linarith
  obtain ⟨f,G,h,n,w⟩ := direct_of_rellich ne (rellich_compactness hd) q (fieldPen ρ B) _ _ p sub
    (by norm_num : (0:ℝ)<1/2) l (fun f G u V C isWeakGradient U t =>
      field_cont_pen cb p (fun i => mem _ _ (isWeakGradient i).1) (mem _ _ U) t)
  refine ⟨(f,G),⟨h,n⟩,fun u hu => ?_⟩
  have e := w _ _ hu.1 hu.2
  unfold fieldPen at e
  simp only [fieldFunctional]
  linarith
end HeightField
end

section
open Set MeasureTheory Filter Topology
open scoped ContDiff
theorem HeightField.positive_solution {ρ : ℝ} (hr : 0 < ρ) {d : ℕ} (hd : 0 < d) {f : ambientSpace d → ℝ}
    (cf : ContDiff ℝ 2 f) (nn : ∀ x : unitSphere d, 0 ≤ f x.val)
    {a : unitSphere d} (pa : 0 < f a.val) {V : unitSphere d → ℝ} (cv : Continuous V)
    (el : ∀ x : unitSphere d, -secondDerivativeSum arc (restrictToSphere f) x = ρ * (f x.val * Real.log (f x.val)) + V x*f x.val) :
    ∀ x : unitSphere d, 0 < f x.val := by
  obtain ⟨M,hm⟩ := isCompact_univ.bddAbove_image cv.neg.continuousOn
  have rank : 1 < Module.rank ℝ (ambientSpace d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [ambientSpace]; omega)
  letI : PreconnectedSpace (unitSphere d) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank 0 1)
  have l : ρ ≤ max M ρ := le_max_right _ _
  refine fun x => positive_on isOpen_univ isPreconnected_univ cf (fun y _ => nn y)
    (hr.le.trans l) ?_ (mem_univ a) pa x (mem_univ x)
  intro y _ h
  have u : -V y ≤ M := hm (mem_image_of_mem _ (mem_univ y))
  have b := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (nn y)) (Real.log_nonpos (nn y) h)
  linarith [el y,mul_le_mul_of_nonneg_right (u.trans (le_max_left M ρ)) (nn y),
    mul_le_mul_of_nonneg_right l b]
namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ}
theorem field_reg_proved (hd : 0 < d) (hr : 0 < ρ) (cb : ContDiffOn ℝ ∞ B fieldBand) :
    fieldRegular d ρ B := by
  intro v m
  have cv := field_height_cont d cb.continuousOn
  obtain ⟨G,mg,j⟩ := field_positive_min hd m
  have h := field_poisson hd cv mg
  unfold fieldSource at h
  rw [j] at h
  obtain ⟨u,cu,e⟩ := field_continuous hd hr cv v m h
  have a : (fun x => |v.1 x|) =ᵐ[sigma d] (fun x => |u x|) := by
    filter_upwards [e] with x hx
    rw [← hx,abs_abs]
  have w := field_transfer (ρ:=ρ) (B:=B) v a h
  have cp := field_coeff_cont cv (fieldFunctional ρ B v)
  have c : Continuous (fieldSource ρ B v (fun x => |u x|)) :=
    (continuous_const.mul (Real.continuous_mul_log.comp cu.abs) |>.add (cp.mul cu.abs)).neg
  obtain ⟨C,p,t⟩ := half_poisson hd w cu.abs c
  obtain ⟨N,hN⟩ := field_quarter_source hr cb v cu.abs (fun _ => abs_nonneg _) p t
  obtain ⟨g,cg,eq,r⟩ := schauder_regularity hd _ _ _ N (1/4) w (by norm_num) (by norm_num) hN
  have co : Continuous (restrictToSphere g) := cg.continuous.comp continuous_subtype_val
  have same := (cu.abs.ae_eq_iff_eq co (μ:=sigma d)).mp eq
  have nn (x : unitSphere d) : 0 ≤ g x.val := (abs_nonneg _).trans_eq (congrFun same x)
  have ae : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val := a.trans eq
  have el (x : unitSphere d) : -sphereLaplacian g x = ρ*(g x.val*Real.log (g x.val)) +
      fieldCoeff B (fieldFunctional ρ B v) x*g x.val := by
    rw [r,fieldSource,neg_neg]

    rw [show |u x| = _ from congrFun same x]
    rfl
  have pos : ∃ x : unitSphere d, 0 < g x.val := by
    by_contra! no
    have height : (∫ x, v.1 x^2 ∂sigma d) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae] with x hx
      rw [← sq_abs,hx,le_antisymm (no x) (nn x)]
      norm_num
    exact zero_ne_one (height.symm.trans m.1.2)
  obtain ⟨x,hx⟩ := pos
  exact ⟨g,⟨cg,positive_solution hr hd cg nn hx cp (fun y => by rw [arc_lap]; exact el y),el⟩,ae⟩

theorem field_asymmetric (hd : 0 < d) (hr : 0 < ρ) (cb : ContDiffOn ℝ ∞ B fieldBand) (s : fieldSigns B) :
    (∃ v : SobolevPair d, fieldLeast ρ B v) ∧ ∀ v : SobolevPair d, fieldLeast ρ B v → fieldAxial v.1 :=
  ⟨field_attain hd hr (field_height_cont d cb.continuousOn),
    fun _ m => field_sign_axial hd hr cb s (field_reg_proved hd hr cb) m⟩
end HeightField
end

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {F : ℝ → ℝ}
def fieldLiftZ (y : ambientSpace d) := 2*y 0/(1+‖y‖^2)
lemma field_lift_mem (y : ambientSpace d) : fieldLiftZ y ∈ fieldBand := by
  apply abs_le.mp
  rw [fieldLiftZ,abs_div,abs_of_pos (by positivity : 0 < 1+‖y‖^2),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
  have l : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
  nlinarith [sq_nonneg (‖y‖-1)]
lemma field_lift_c (d : ℕ) : ContDiff ℝ ∞ (fieldLiftZ (d:=d)) := by
  unfold fieldLiftZ
  exact (by fun_prop : ContDiff ℝ ∞ (fun y : ambientSpace d => 2*y 0)).div
    (contDiff_const.add (show ContDiff ℝ ∞ (fun y : ambientSpace d => ‖y‖^2) from contDiff_norm_sq ℝ)) (fun _ => by dsimp; positivity)
@[simp] lemma field_lift_val (x : unitSphere d) : fieldLiftZ x.val = height x := by
  simp [fieldLiftZ,height]; ring
lemma field_lift_d (x : unitSphere d) (w : ambientSpace d) :
    fderiv ℝ fieldLiftZ x.val w = w 0-height x*⟪x.val,w⟫ := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have t := ((hasFDerivAt_id x.val).norm_sq.const_add (1:ℝ)).mul
    (((field_lift_c d).differentiable (by simp) x.val).hasFDerivAt)
  have e : (fun y : ambientSpace d => (1+‖id y‖^2)*fieldLiftZ y) = fun y => 2*L y := by
    funext y
    simp [fieldLiftZ,L]
    field_simp
  simp only [Pi.mul_def,e] at t
  have p := congrArg (fun A : ambientSpace d →L[ℝ] ℝ => A w)
    (t.unique ((L.hasFDerivAt (x:=x.val)).const_mul 2))
  simp [L] at p
  linarith
def fieldLift (F : ℝ → ℝ) (y : ambientSpace d) := F (fieldLiftZ y)
lemma field_lift_smooth (d : ℕ) (c : ContDiffOn ℝ ∞ F fieldBand) :
    ContDiff ℝ ∞ (fieldLift (d:=d) F) :=
  contDiffOn_univ.mp (c.comp (field_lift_c d).contDiffOn (fun y _ => field_lift_mem y))
def fieldDir (x : unitSphere d) := (pole d).val-height x • x.val
lemma field_grad_lift (c : ContDiffOn ℝ ∞ F fieldBand) (x : unitSphere d) :
    tangentGradient (fieldLift F) x = fieldSlope F (height x) • fieldDir x := by
  have h := (c.differentiableOn (by simp) _ (field_lift_mem x.val)).hasDerivWithinAt.comp_hasFDerivAt
    x.val (((field_lift_c d).differentiable (by simp) x.val).hasFDerivAt)
    (Eventually.of_forall field_lift_mem)
  rw [field_lift_val] at h
  have e : gradient (fieldLift F) x.val = fieldSlope F (height x) • fieldDir x := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left ((field_lift_smooth d c).differentiable (by simp) _)]
    change fderiv ℝ (F ∘ fieldLiftZ) x.val w = _
    rw [h.fderiv,real_inner_smul_left]
    simp [fieldSlope,field_lift_d,fieldDir,inner_sub_left,real_inner_smul_left,pole,
      EuclideanSpace.inner_single_left]
  rw [tangentGradient,e,real_inner_smul_left]
  simp [fieldDir,inner_sub_left,real_inner_smul_left,pole,height,EuclideanSpace.inner_single_left]
lemma field_slope_smooth (c : ContDiffOn ℝ ∞ F fieldBand) : ContDiffOn ℝ ∞ (fieldSlope F) fieldBand :=
  c.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
lemma field_potential_smooth (d : ℕ) (r : ℝ) (c : ContDiffOn ℝ ∞ F fieldBand) :
    ContDiffOn ℝ ∞ (fieldPotential d r F) fieldBand := by
  have u := field_slope_smooth c
  have v := field_slope_smooth u
  unfold fieldPotential
  unfold fieldSlope fieldBand at *
  dsimp
  fun_prop
end HeightField
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

def fieldMulti (F : ℝ → ℝ) (v : SobolevPair d) : SobolevPair d :=
  (fun x => v.1 x*F (height x),fun x => F (height x) • v.2 x + v.1 x • (fieldSlope F (height x) • fieldDir x))
variable {v : SobolevPair d} {V : ℝ → ℝ}
lemma field_multi_h (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    isWeakGradient (fieldMulti V v).1 (fieldMulti V v).2 := by
  have q := h.times (field_lift_smooth d c)
  simp only [field_grad_lift c,fieldLift,field_lift_val] at q
  exact q

lemma field_dir_pole (x : unitSphere d) : ⟪fieldDir x,(pole d).val⟫ = 1-height x^2 := by
  simp [fieldDir,inner_sub_left,pole,height,EuclideanSpace.inner_single_right]
  ring

def fieldDrift (d : ℕ) (V : ℝ → ℝ) (t : ℝ) :=
  (1-t^2)*fieldSlope (fieldSlope V) t - d*t*fieldSlope V t
lemma field_drift_c (d : ℕ) (c : ContDiffOn ℝ ∞ V fieldBand) :
    ContinuousOn (fieldDrift d V) fieldBand := by
  have u := field_slope_cont c
  have w := field_slope_cont (field_slope_smooth c)
  unfold fieldDrift; fun_prop

def fieldMixed (V : ℝ → ℝ) (v : SobolevPair d) (x : unitSphere d) :=
  fieldSlope V (height x)*(v.1 x*⟪v.2 x,(pole d).val⟫)
lemma field_mix_int (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    Integrable (fieldMixed V v) (sigma d) :=
  integrable_mul_continuous (h.1.integrable_mul (h.2.1.inner_const _)) (field_height_cont d (field_slope_cont c))

lemma field_balance (hd : 0 < d) (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    (∫ x, fieldMixed V v x ∂sigma d) = -(fieldIntegral (fieldDrift d V) v.1)/2 := by
  let u := fieldMulti (fieldSlope V) v
  have l := field_multi_h (field_slope_smooth c) h
  have e := field_cross_pair hd h l
  have m : MemLp (fun x => d*height x*v.1 x-⟪v.2 x,(pole d).val⟫) 2 (sigma d) :=
    (h.1.smul ((show Continuous (fun x : unitSphere d => d*height x) by unfold height; fun_prop
      ).memLp_of_hasCompactSupport (p:=⊤) (HasCompactSupport.of_compactSpace _))).sub
      (h.2.1.inner_const _)
  have i := l.1.integrable_mul m
  have j := h.1.integrable_mul (l.2.1.inner_const (pole d).val)
  simp only [Pi.mul_def] at i j
  simp_rw [real_inner_smul_right] at e
  have a := sub_eq_zero.mpr e
  rw [← integral_sub i j] at a
  have r := integrable_mul_continuous h.1.integrable_sq (field_height_cont d (field_drift_c d c))
  have b := (field_mix_int c h).const_mul 2
  have t : -(fieldIntegral (fieldDrift d V) v.1)-2*(∫ x, fieldMixed V v x ∂sigma d) = 0 := by
    rw [fieldIntegral,← integral_neg,← integral_const_mul,← integral_sub (by exact r.neg) b]
    refine Eq.trans (integral_congr_ae ?_) a
    filter_upwards with x
    simp only [fieldMulti,fieldMixed,fieldDrift,inner_add_left,real_inner_smul_left,field_dir_pole]
    ring
  linarith
end HeightField
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {V : ℝ → ℝ} {v : SobolevPair d}
def fieldDensity (V : ℝ → ℝ) (x : unitSphere d) := Real.exp (V (height x))/fieldPartition d V
lemma field_zpos (d : ℕ) (c : ContDiffOn ℝ ∞ V fieldBand) : 0 < fieldPartition d V :=
  integral_pos_of_integrable_nonneg_nonzero (field_height_cont d c.continuousOn).rexp
    (cont_int (field_height_cont d c.continuousOn).rexp)
    (fun _ => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
lemma field_integrate (c : ContDiffOn ℝ ∞ V fieldBand) (f : unitSphere d → ℝ) :
    (∫ x, f x ∂fieldLaw d V) = ∫ x, fieldDensity V x*f x ∂sigma d := by
  unfold fieldLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (((field_height_cont d c.continuousOn).rexp).div_const _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (field_zpos d c).le),smul_eq_mul]
  rfl
def fieldFactor (d : ℕ) (V : ℝ → ℝ) (t : ℝ) := Real.exp ((Real.log (fieldPartition d V)-V t)/2)
def fieldBack (V : ℝ → ℝ) (v : SobolevPair d) := fieldMulti (fieldFactor d V) v
def fieldForward (V : ℝ → ℝ) (v : SobolevPair d) := fieldMulti (fun t => (fieldFactor d V t)⁻¹) v
lemma field_factor_c (d : ℕ) (c : ContDiffOn ℝ ∞ V fieldBand) :
    ContDiffOn ℝ ∞ (fieldFactor d V) fieldBand := by
  unfold fieldFactor; fun_prop
lemma field_back_h (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    isWeakGradient (fieldBack V v).1 (fieldBack V v).2 := field_multi_h (field_factor_c d c) h
lemma field_forward_h (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    isWeakGradient (fieldForward V v).1 (fieldForward V v).2 :=
  field_multi_h ((field_factor_c d c).inv (fun _ _ => (Real.exp_pos _).ne')) h

lemma field_factor_d (c : ContDiffOn ℝ ∞ V fieldBand) (x : unitSphere d) :
    fieldSlope (fieldFactor d V) (height x) = fieldFactor d V (height x)*(-fieldSlope V (height x)/2) := by
  have u := abs_le.mp (abs_height_le_one x)
  have e := (c.differentiableOn (by simp) _ u).hasDerivWithinAt
  exact (((e.const_sub (Real.log (fieldPartition d V))).div_const 2).exp).derivWithin
    (uniqueDiffOn_Icc (by norm_num) _ u)

lemma field_factor_sq (c : ContDiffOn ℝ ∞ V fieldBand) (x : unitSphere d) :
    fieldDensity V x*fieldFactor d V (height x)^2 = 1 := by
  have e := field_zpos d c
  rw [fieldDensity,fieldFactor,sq,← Real.exp_add,add_halves,Real.exp_sub,Real.exp_log e]
  field_simp
lemma field_back_sq (c : ContDiffOn ℝ ∞ V fieldBand) (v : SobolevPair d) (x : unitSphere d) :
    fieldDensity V x*(fieldBack V v).1 x^2 = v.1 x^2 := by
  simp only [fieldBack,fieldMulti,mul_pow]
  rw [mul_left_comm,field_factor_sq c,mul_one]
lemma field_back_unit (c : ContDiffOn ℝ ∞ V fieldBand) (m : v ∈ admissible d) :
    fieldUnit V (fieldBack V v) := by
  refine ⟨field_back_h c m.1,?_⟩
  rw [field_integrate c]
  simp_rw [field_back_sq c]
  exact m.2
lemma field_forward_unit (c : ContDiffOn ℝ ∞ V fieldBand) (m : fieldUnit V v) :
    fieldForward V v ∈ admissible d := by
  refine ⟨field_forward_h c m.1,?_⟩
  have h := m.2
  rw [field_integrate c] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  rw [← field_back_sq c (fieldForward V v)]
  simp [fieldForward,fieldBack,fieldMulti,fieldFactor,Real.exp_ne_zero]
end HeightField
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {V : ℝ → ℝ} {v : SobolevPair d}
def fieldSquare (V : ℝ → ℝ) (t : ℝ) := (1-t^2)*fieldSlope V t^2
lemma field_square_c (c : ContDiffOn ℝ ∞ V fieldBand) : ContinuousOn (fieldSquare V) fieldBand := by
  have := field_slope_cont c
  unfold fieldSquare; fun_prop
lemma field_back_norm (c : ContDiffOn ℝ ∞ V fieldBand) (v : SobolevPair d) (x : unitSphere d)
    (h : ⟪v.2 x,x.val⟫ = 0) :
    fieldDensity V x*‖(fieldBack V v).2 x‖^2 =
    ‖v.2 x‖^2-fieldMixed V v x+1/4*(fieldSquare V (height x)*v.1 x^2) := by
  have g : ⟪v.2 x,fieldDir x⟫ = ⟪v.2 x,(pole d).val⟫ := by
    rw [fieldDir,inner_sub_right,real_inner_smul_right,h]; ring
  have n : ‖fieldDir x‖^2 = 1-height x^2 := by
    rw [fieldDir,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp [pole,height,EuclideanSpace.inner_single_left]; ring
  simp only [fieldBack,fieldMulti,field_factor_d c,fieldMixed,fieldSquare]
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,g]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,n]
  linear_combination (‖v.2 x‖^2-fieldSlope V (height x)*(v.1 x*⟪v.2 x,(pole d).val⟫)
    +1/4*((1-height x^2)*fieldSlope V (height x)^2*v.1 x^2)) * field_factor_sq c x

lemma field_back_energy (hd : 0 < d) (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    (∫ x, ‖(fieldBack V v).2 x‖^2 ∂fieldLaw d V) =
    dirichletEnergy v.2 + fieldIntegral (fieldDrift d V) v.1/2 + fieldIntegral (fieldSquare V) v.1/4 := by
  rw [field_integrate c]
  refine Eq.trans (integral_congr_ae (h.2.2.1.mono fun x hx => field_back_norm c v x hx)) ?_
  have i := h.2.1.norm.integrable_sq
  have j := field_mix_int c h
  have k := integrable_mul_continuous h.1.integrable_sq (field_height_cont d (field_square_c c))
  rw [integral_add (by exact i.sub j) (k.const_mul _),integral_sub i j,integral_const_mul,
    field_balance hd c h]
  unfold fieldIntegral dirichletEnergy
  ring

lemma field_back_log (c : ContDiffOn ℝ ∞ V fieldBand) (v : SobolevPair d) (x : unitSphere d) :
    fieldDensity V x*((fieldBack V v).1 x^2*Real.log ((fieldBack V v).1 x^2)) =
    v.1 x^2*Real.log (v.1 x^2)+Real.log (fieldPartition d V)*v.1 x^2-V (height x)*v.1 x^2 := by
  rw [← mul_assoc,field_back_sq c]
  by_cases q : v.1 x = 0
  · simp [q]
  simp only [fieldBack,fieldMulti,mul_pow,fieldFactor]
  rw [Real.log_mul (pow_ne_zero _ q) (pow_ne_zero _ (Real.exp_pos _).ne'),
    Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  ring

lemma field_back_ent (hd : 0 < d) (c : ContDiffOn ℝ ∞ V fieldBand) (h : v ∈ admissible d) :
    entropy (fieldLaw d V) (fun x => (fieldBack V v).1 x^2) =
    fieldLogMass v.1 + Real.log (fieldPartition d V)-fieldIntegral V v.1 := by
  have i := log_int hd h.1
  have j := h.1.1.integrable_sq.const_mul (Real.log (fieldPartition d V))
  have k := integrable_mul_continuous h.1.1.integrable_sq (field_height_cont d c.continuousOn)
  unfold entropy
  rw [(field_back_unit c h).2,Real.log_one,mul_zero,sub_zero,field_integrate c]
  simp_rw [field_back_log c]
  rw [integral_sub (by exact i.add j) k,integral_add i j,integral_const_mul,h.2,mul_one]
  rfl

lemma field_field_split (r : ℝ) (c : ContDiffOn ℝ ∞ V fieldBand) (h : isWeakGradient v.1 v.2) :
    fieldIntegral (fieldPotential d r V) v.1 =
      2*(fieldIntegral (fieldDrift d V) v.1 + r*fieldIntegral V v.1) + fieldIntegral (fieldSquare V) v.1 := by
  have i := integrable_mul_continuous h.1.integrable_sq (field_height_cont d (field_drift_c d c))
  have j := integrable_mul_continuous h.1.integrable_sq (field_height_cont d c.continuousOn)
  have k := integrable_mul_continuous h.1.integrable_sq (field_height_cont d (field_square_c c))
  unfold fieldIntegral
  rw [← integral_const_mul,← integral_add i (j.const_mul _),← integral_const_mul,
    ← integral_add (by exact (i.add (j.const_mul r)).const_mul 2) k]
  apply integral_congr_ae
  filter_upwards with x
  unfold fieldPotential fieldSquare fieldDrift fieldSlope fieldBand
  dsimp
  ring

theorem field_change (hd : 0 < d) (r : ℝ) (c : ContDiffOn ℝ ∞ V fieldBand) (h : v ∈ admissible d) :
    fieldCost V r (fieldBack V v) = 4*fieldFunctional r (fieldPotential d r V) v-2*r*Real.log (fieldPartition d V) := by
  rw [fieldCost,field_back_energy hd c h.1,field_back_ent hd c h,fieldFunctional,field_field_split r c h.1]
  ring
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
def fieldAxialMinimum (d : ℕ) (r : ℝ) (V : ℝ → ℝ) :=
  (∃ v : SobolevPair d, fieldMinimum V r v) ∧ (∀ v : SobolevPair d, fieldMinimum V r v → fieldAxial v.1)
def fieldConcaveBound (d : ℕ) (r : ℝ) (V : ℝ → ℝ) :=
  r = d → ConcaveOn ℝ (Icc (-1) 1) V → ∀ v : SobolevPair d, isWeakGradient v.1 v.2 → 0 ≤ fieldCost V r v
lemma field_separate (d : ℕ) (r : ℝ) (V : ℝ → ℝ) :
    widerConclusion d r V ↔ fieldAxialMinimum d r V ∧ fieldConcaveBound d r V :=
  and_assoc.symm
variable {d : ℕ}
def fieldCentered (B : ℝ → ℝ) (C : ℝ) (v : SobolevPair d) :=
  functional 0 v + (∫ x, (B (height x)-C)*v.1 x^2 ∂sigma d)/4

lemma field_centered_eq {B : ℝ → ℝ} {C b : ℝ} (hb : 0 ≤ b)
    (e : ∀ t ∈ Icc (-1:ℝ) 1, B t = C-b*t^2) (v : SobolevPair d) :
    fieldCentered B C v = functional (Real.sqrt b) v := by
  have h : (∫ x, (B (height x)-C)*v.1 x^2 ∂sigma d) =
      -b * ∫ x, height x^2*v.1 x^2 ∂sigma d := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [e _ (abs_le.mp (abs_height_le_one x))]
    ring
  unfold fieldCentered functional perturbation
  rw [h,Real.sq_sqrt hb]
  ring

theorem field_quadratic (hd : 0 < d) {B : ℝ → ℝ} (q : fieldQuadratic B) :
    ∃ C : ℝ, let M := fun v : SobolevPair d => v ∈ admissible d ∧
        ∀ w ∈ admissible d, fieldCentered B C v ≤ fieldCentered B C w
      (∃ v, M v) ∧ ∀ v, M v → fieldAxial v.1 := by
  obtain ⟨C,b,hb,e⟩ := q
  refine ⟨C,?_⟩
  simp only [field_centered_eq hb e]
  let k := Real.sqrt b
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  refine ⟨exists_minimizer (smooth_weak_gradient d) (rellich_compactness hd) (perturbation_estimates hd k),?_⟩
  intro v m
  obtain ⟨a,s,_,hs⟩ := classify_minimizer hd hk (u:=v) m
  exact ⟨fun t => a*Real.exp (s*t/2),hs⟩
end HeightField
end

section
open MeasureTheory Set
open scoped ContDiff

namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B V : ℝ → ℝ} {v : SobolevPair d}
lemma field_center_shift (c : ContinuousOn B fieldBand) (C : ℝ) (h : v ∈ admissible d) :
    fieldCentered B C v = fieldFunctional d B v-C/4 := by
  have i := integrable_mul_continuous h.1.1.integrable_sq (field_height_cont d c)
  have e : (∫ x, (B (height x)-C)*v.1 x^2 ∂sigma d) = fieldIntegral B v.1 - C := by
    simp_rw [sub_mul]
    rw [integral_sub i (h.1.1.integrable_sq.const_mul _),integral_const_mul,h.2,mul_one]
    rfl
  rw [fieldCentered,e]
  unfold functional perturbation fieldFunctional fieldLogMass
  ring

theorem field_conjugate (hd : 0 < d) (hr : 0 < ρ) (c : ContDiffOn ℝ ∞ B fieldBand)
    (s : fieldSigns B ∨ (ρ = d ∧ fieldQuadratic B)) :
    (∃ v : SobolevPair d, fieldLeast ρ B v) ∧ ∀ v : SobolevPair d, fieldLeast ρ B v → fieldAxial v.1 := by
  rcases s with s|⟨rfl,q⟩
  · exact field_asymmetric hd hr c s
  obtain ⟨C,_,ax⟩ := field_quadratic hd q
  refine ⟨field_attain hd hr (field_height_cont d c.continuousOn),fun v m => ax v ⟨m.1,?_⟩⟩
  intro w hw
  rw [field_center_shift c.continuousOn C m.1,field_center_shift c.continuousOn C hw]
  exact sub_le_sub (m.2 w hw) le_rfl

lemma field_inverse (V : ℝ → ℝ) (v : SobolevPair d) : (fieldBack V (fieldForward V v)).1 = v.1 := by
  ext x
  simp [fieldForward,fieldBack,fieldMulti,fieldFactor,Real.exp_ne_zero]
lemma field_cost_forward (hd : 0 < d) (ρ : ℝ) (c : ContDiffOn ℝ ∞ V fieldBand) (m : fieldUnit V v) :
    fieldCost V ρ v = 4*fieldFunctional ρ (fieldPotential d ρ V) (fieldForward V v)-2*ρ*Real.log (fieldPartition d V) := by
  rw [← field_change hd ρ c (field_forward_unit c m)]
  have g := isWeakGradient.unique m.1 (field_back_h c (field_forward_h c m.1)) (field_inverse V v).symm.eventuallyEq
  unfold fieldCost
  rw [field_inverse,field_integrate c,field_integrate c (fun x => ‖(fieldBack V (fieldForward V v)).2 x‖^2)]
  congr 2
  apply integral_congr_ae
  filter_upwards [g] with x hx
  rw [hx]

lemma field_min_forward (hd : 0 < d) (c : ContDiffOn ℝ ∞ V fieldBand) (m : fieldMinimum V ρ v) :
    fieldLeast ρ (fieldPotential d ρ V) (fieldForward V v) := by
  refine ⟨field_forward_unit c m.1,?_⟩
  intro w hw
  have l := m.2 _ (field_back_unit c hw)
  rw [field_cost_forward hd ρ c m.1,field_change hd ρ c hw] at l
  linarith
lemma field_min_back (hd : 0 < d) (c : ContDiffOn ℝ ∞ V fieldBand)
    (m : fieldLeast ρ (fieldPotential d ρ V) v) : fieldMinimum V ρ (fieldBack V v) := by
  refine ⟨field_back_unit c m.1,?_⟩
  intro w hw
  rw [field_change hd ρ c m.1,field_cost_forward hd ρ c hw]
  linarith [m.2 _ (field_forward_unit c hw)]

theorem field_wider_axial (hd : 0 < d) (hr : 0 < ρ) (c : ContDiffOn ℝ ∞ V fieldBand)
    (s : fieldSigns (fieldPotential d ρ V) ∨ (ρ = d ∧ fieldQuadratic (fieldPotential d ρ V))) :
    fieldAxialMinimum d ρ V := by
  obtain ⟨⟨v,m⟩,ax⟩ := field_conjugate hd hr (field_potential_smooth d ρ c) s
  refine ⟨⟨_,field_min_back hd c m⟩,?_⟩
  intro w hw
  obtain ⟨p,hp⟩ := ax _ (field_min_forward hd c hw)
  refine ⟨fun t => p t * fieldFactor d V t,?_⟩
  filter_upwards [hp] with x hx
  rw [← hx]
  exact (congrFun (field_inverse V w) x).symm
end HeightField
end

end TiltedSphere
