import TiltedSphere.Main.SpectralGap
import TiltedSphere.Main.TheoremOne

/-! Estimate the Taylor remainder of entropy near a normalized mode. Absorb it with the strict spectral gap. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set Filter Topology

namespace Spectral.StabilityProof

def entropyRemainder (x : ℝ) := x^2*Real.log (x^2)-x^2+1-2*(x-1)^2

lemma response_derivative (x : ℝ) : HasDerivAt entropyRemainder (4*(x*Real.log x-x+1)) x := by
  have b := hasDerivAt_id' x
  have a := (((has_deriv_at_entropy_integrand x).sub (b.pow 2)).add_const 1).sub (((b.sub_const 1).pow 2).const_mul 2)
  exact a.congr_deriv (by unfold entropySlope; norm_num; ring)

lemma near_one {x : ℝ} (p : 0 ≤ x) :
    entropyRemainder x ≤ 4*|x-1|^3 := by
  have d : Differentiable ℝ entropyRemainder := fun t => (response_derivative t).differentiableAt
  have e : entropyRemainder 1 = 0 := by norm_num [entropyRemainder]
  rcases lt_trichotomy x 1 with l|l|l
  · obtain ⟨y,h,b⟩ := exists_deriv_eq_slope entropyRemainder l d.continuous.continuousOn d.differentiableOn
    have j := p.trans_lt h.1
    have a := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos j) j.le
    rw [mul_sub,mul_inv_cancel₀ j.ne'] at a
    rw [(response_derivative y).deriv,e,eq_div_iff (by linarith : 1-x ≠ 0)] at b
    nlinarith [mul_nonneg (show 0 ≤ 4*(y*Real.log y-y+1) by linarith) (sub_nonneg.mpr l.le),
      show 0 ≤ |x-1|^3 by positivity]
  · simp [l,e]
  obtain ⟨y,h,b⟩ := exists_deriv_eq_slope entropyRemainder l d.continuous.continuousOn d.differentiableOn
  have j := zero_lt_one.trans h.1
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos j) j.le
  rw [(response_derivative y).deriv,e,eq_div_iff (by linarith : x-1 ≠ 0)] at b
  rw [abs_of_pos (sub_pos.mpr l)]
  have t : 4*(y*Real.log y-y+1) ≤ 4*(x-1)^2 := by nlinarith [h.1,h.2]
  linarith [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr l.le)]

lemma taylor {q : ℝ} (p : 2 < q) (l : q ≤ 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, x^2*Real.log (x^2) ≤ x^2-1+2*(x-1)^2+B*|x-1|^q := by
  let B := 5+2/(q-2)*2^q
  have a : 0 < q-2 := by linarith
  have bp : 0 < 2/(q-2) := by positivity
  have b : 4 ≤ B := by unfold B; linarith [mul_pos bp (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)]
  refine ⟨B,by linarith,fun x => ?_⟩
  have h : |(|x|-1)| ≤ |x-1| := by simpa using abs_abs_sub_abs_le_abs_sub x 1
  have g : entropyRemainder |x| ≤ B*|x-1|^q := by
    rcases le_total |x| 2 with m|m
    · refine (near_one (abs_nonneg x)).trans (mul_le_mul b ?_ (by positivity) (by linarith))
      rw [← Real.rpow_natCast]; norm_num only [Nat.cast_ofNat]
      exact (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [abs_nonneg x]) (by linarith) l).trans
        (Real.rpow_le_rpow (abs_nonneg _) h (by linarith))
    have y : 1 ≤ |x-1| := by linarith [le_abs_self (|x|-1)]
    have t := (le_abs_self _).trans (show |x^2*Real.log (x^2)| ≤ 1+2/(q-2)*|x|^q by
      simpa using entropy_growth x p)
    have j := Real.rpow_le_rpow (abs_nonneg x) (show |x| ≤ 2*|x-1| by linarith [le_abs_self (|x|-1)])
      (show 0 ≤ q by linarith)
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at j
    unfold B entropyRemainder
    rw [sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left j bp.le,Real.one_le_rpow y (show 0 ≤ q by linarith),sq_nonneg (|x|-1)]
  unfold entropyRemainder at g
  rw [sq_abs] at g
  nlinarith [sq_le_sq.mpr h]

lemma rescaled {q B : ℝ} (t : ∀ x : ℝ, x^2*Real.log (x^2) ≤ x^2-1+2*(x-1)^2+B*|x-1|^q)
    (x a : ℝ) (p : a ≠ 0) :
    x^2*Real.log (x^2) - Real.log (a^2)*x^2 ≤
      x^2-a^2+2*(x-a)^2+(a^2*B/|a|^q)*|x-a|^q := by
  by_cases height : x = 0
  · have j := mul_le_mul_of_nonneg_left (t 0) (sq_nonneg a)
    have h := (Real.rpow_pos_of_pos (abs_pos.mpr p) q).ne'
    subst x
    simp [div_mul_cancel₀ _ h] at j ⊢
    nlinarith
  have j := mul_le_mul_of_nonneg_left (t (x/a)) (sq_nonneg a)
  rw [div_pow,Real.log_div (pow_ne_zero _ height) (pow_ne_zero _ p),div_sub_one p,
    div_pow,abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _)] at j
  convert j using 1 <;> field_simp
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.StabilityProof
open Gap
variable {d : ℕ} {u : SobolevPair d} {b k : ℝ}

def line (d : ℕ) (b k : ℝ) : SobolevPair d := (restrictToSphere (exponentialMode b (k/2)), tangentGradient (exponentialMode b (k/2)))
def diff (u v : SobolevPair d) : SobolevPair d := (fun x => u.1 x-v.1 x, fun x => u.2 x-v.2 x)
def size (u : SobolevPair d) := mass u.1 + dirichletEnergy u.2
def form (k : ℝ) (u : SobolevPair d) := dirichletEnergy u.2 + gapPotential k u.1

lemma difference_weak {v : SobolevPair d} (h : isWeakGradient u.1 u.2) (j : isWeakGradient v.1 v.2) :
    isWeakGradient (diff u v).1 (diff u v).2 := by
  simpa [diff,sub_eq_add_neg] using h.linear j (-1)

lemma ground_b (h : isWeakGradient u.1 u.2) (b k : ℝ) :
    (∫ x, ⟪u.2 x,(line d b k).2 x⟫ ∂sigma d) =
      -(∫ x, quadraticPotential d k (height x)*(u.1 x*(line d b k).1 x) ∂sigma d) := by
  trans k/2*(∫ x, exponentialMode b (k/2) x.val * ⟪u.2 x,(pole d).val⟫ ∂sigma d)
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.2.2.1] with x hx
    simp only [line,wave_grad,real_inner_smul_right,inner_sub_right,hx]
    ring
  rw [h.2.2.2 _ _ (cont_diff_wave _ _),← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_grad,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (pole d).property,
    real_inner_comm (pole d).val x.val,show ⟪(pole d).val,x.val⟫ = height x from pole_height x]
  unfold quadraticPotential line restrictToSphere
  ring

lemma line_weak (d : ℕ) (b k : ℝ) : isWeakGradient (line d b k).1 (line d b k).2 :=
  smooth_weak_gradient d _ (cont_diff_wave _ _)

lemma form_line (d : ℕ) (b k : ℝ) : form k (line d b k) = 0 := by
  have e := ground_b (line_weak d b k) b k
  simp only [real_inner_self_eq_norm_sq,← sq] at e
  unfold form dirichletEnergy gapPotential
  exact add_eq_zero_iff_eq_neg.mpr e

lemma form_diff (h : isWeakGradient u.1 u.2) (b k : ℝ) :
    form k (diff u (line d b k)) = form k u := by
  let v := line d b k
  have i := line_weak d b k
  have j : Integrable (fun x => u.1 x*v.1 x) (sigma d) := h.1.integrable_mul i.1
  have t : Integrable (fun x => ⟪u.2 x,v.2 x⟫) (sigma d) :=
    (h.2.1.norm.integrable_mul i.2.1.norm).mono' (h.2.1.1.inner i.2.1.1)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have g : dirichletEnergy (diff u v).2 = dirichletEnergy u.2+dirichletEnergy v.2-2*(∫ x, ⟪u.2 x,v.2 x⟫ ∂sigma d) := by
    unfold dirichletEnergy
    rw [← integral_add h.2.1.norm.integrable_sq i.2.1.norm.integrable_sq,
      ← integral_const_mul,← integral_sub (show Integrable (fun x => ‖u.2 x‖^2+‖v.2 x‖^2) (sigma d)
       from h.2.1.norm.integrable_sq.add i.2.1.norm.integrable_sq) (t.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [diff,norm_sub_sq_real]; ring
  have p : gapPotential k (diff u v).1 = gapPotential k u.1+gapPotential k v.1-
      2*(∫ x, quadraticPotential d k (height x)*(u.1 x*v.1 x) ∂sigma d) := by
    have a := integrable_mul_continuous h.1.integrable_sq (vc d k)
    have c := integrable_mul_continuous i.1.integrable_sq (vc d k)
    unfold gapPotential
    rw [← integral_add a c,← integral_const_mul,← integral_sub
      (show Integrable (fun x => quadraticPotential d k (height x)*u.1 x^2+quadraticPotential d k (height x)*v.1 x^2) (sigma d)
        from a.add c) ((integrable_mul_continuous j (vc d k)).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [diff]; ring
  have e := form_line d b k
  unfold form at *
  change dirichletEnergy (diff u v).2 + gapPotential k (diff u v).1 = _
  rw [g,p]
  unfold v
  linarith [ground_b h b k]

lemma line_mass (n : line d b k ∈ admissible d) : b^2 * partitionFunction d k = 1 := by
  have j := n.2
  simp only [line,restrictToSphere,wave_sq,integral_const_mul] at j
  exact j

lemma penalty (m : u ∈ admissible d) (n : line d b k ∈ admissible d) :
    Gap.penaltyScale d k * (exponentialMoment k (diff u (line d b k)).1 0)^2 =
      (d+1:ℝ)/4 * (mass (diff u (line d b k)).1)^2 := by
  let v := line d b k
  let g := (diff u v).1
  have h := difference_weak m.1 n.1
  have j : mass g = -2*b*exponentialMoment k g 0 := by
    have i := integrable_mul_continuous (h.1.integrable (by norm_num)) (wc k 0)
    have l : mass g = (∫ x, u.1 x^2 ∂sigma d) - (∫ x, v.1 x^2 ∂sigma d) -
        2*b*exponentialMoment k g 0 := by
      unfold exponentialMoment mass
      rw [← integral_sub m.1.1.integrable_sq n.1.1.integrable_sq,← integral_const_mul,
        ← integral_sub (show Integrable (fun x => u.1 x^2-v.1 x^2) (sigma d)
          from m.1.1.integrable_sq.sub n.1.1.integrable_sq) (i.const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      rw [w_zero]
      simp only [g,v,diff,line,restrictToSphere,exponentialMode]
      ring
    rw [m.2,show (∫ x, v.1 x^2 ∂sigma d) = 1 from n.2] at l
    linarith
  change Gap.penaltyScale d k * exponentialMoment k g 0 ^ 2 = _ * mass g ^ 2
  unfold Gap.penaltyScale
  rw [j,div_eq_mul_inv,← eq_inv_of_mul_eq_one_left (line_mass n)]
  ring

lemma en_bound (k : ℝ) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : SobolevPair d, isWeakGradient u.1 u.2 → size u ≤ form k u + B*mass u.1 := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (vc d k).continuousOn
  have bp := (norm_nonneg _).trans (hB (pole d) trivial)
  refine ⟨B+1,by linarith,fun u h => ?_⟩
  have j : (∫ x, -B*u.1 x^2 ∂sigma d) ≤ gapPotential k u.1 :=
    integral_mono (h.1.integrable_sq.const_mul _) (integrable_mul_continuous h.1.integrable_sq (vc d k))
      fun x => mul_le_mul_of_nonneg_right (abs_le.mp (by simpa using hB x trivial)).1 (sq_nonneg _)
  rw [integral_const_mul] at j
  unfold size form mass
  linarith
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.StabilityProof
open Gap
variable {d : ℕ} {u : SobolevPair d} {b k q : ℝ}

def relative (k : ℝ) (u : SobolevPair d) := fun x =>
  u.1 x^2*Real.log (u.1 x^2) - (k*height x-Real.log (partitionFunction d k))*u.1 x^2

lemma rel_int (hd : 0 < d) (k : ℝ) (m : u ∈ admissible d) :
    Integrable (relative k u) (sigma d) :=
  (log_int hd m.1).sub (integrable_mul_continuous m.1.1.integrable_sq (by unfold height; fun_prop))

lemma deficit (hd : 0 < d) (k : ℝ) (m : u ∈ admissible d) :
    functional k u-minimumValue d k = form k u - d/2*(∫ x, relative k u x ∂sigma d) := by
  have j := height_integrable m.1 1
  simp only [pow_one] at j
  unfold form relative functional perturbation minimumValue
  simp_rw [sub_mul (k*height _) (Real.log _),mul_assoc k (height _)]
  rw [potential_eq k m,integral_sub (log_int hd m.1)
    (show Integrable (fun x => k*(height x*u.1 x^2)-Real.log (partitionFunction d k)*u.1 x^2) (sigma d)
      from (j.const_mul k).sub (m.1.1.integrable_sq.const_mul _)),
    integral_sub (j.const_mul k) (m.1.1.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul,m.2]
  ring

lemma scalar_bound (n : line d b k ∈ admissible d) (p : 2 < q) (l : q ≤ 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : SobolevPair d, ∀ x, relative k u x ≤
      u.1 x^2-(line d b k).1 x^2+2*(diff u (line d b k)).1 x^2 +
      B*|(diff u (line d b k)).1 x|^q := by
  obtain ⟨C,_,t⟩ := taylor p l
  let a := (line d b k).1
  have bp : b ≠ 0 := by intro e; simpa [e] using line_mass n
  have j (x) : a x ≠ 0 := mul_ne_zero bp (Real.exp_ne_zero _)
  have c : Continuous a := (cont_diff_wave _ _).continuous.comp continuous_subtype_val
  have e : Continuous (fun x => a x^2*C/|a x|^q) :=
    ((c.pow 2).mul continuous_const).div (c.abs.rpow_const (fun x => Or.inr (by linarith)))
      (fun x => (Real.rpow_pos_of_pos (abs_pos.mpr (j x)) q).ne')
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn e.continuousOn
  refine ⟨|B|+1,by positivity,fun u x => ?_⟩
  have h := rescaled t (u.1 x) (a x) (j x)
  rw [show Real.log (a x^2) = k*height x-Real.log (partitionFunction d k) from wave_mass b k n.2 x] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((show |a x^2*C/|a x|^q| ≤ B by simpa only [Real.norm_eq_abs] using hB x trivial).trans
      (by linarith [le_abs_self B]))) (Real.rpow_nonneg (abs_nonneg _) _)) _)

def momentQ (q : ℝ) (u : SobolevPair d) := ∫ x, |u.1 x|^q ∂sigma d
lemma remainder (hd : 0 < d) (n : line d b k ∈ admissible d)
    (p : 2 < q) (l : q ≤ 3) (s : (d:ℝ)*(q-2)<2*q) :
    ∃ B : ℝ, 0 < B ∧ ∀ u ∈ admissible d,
      (∫ x, relative k u x ∂sigma d) ≤ 2*mass (diff u (line d b k)).1+
        B*momentQ q (diff u (line d b k)) := by
  obtain ⟨B,bp,h⟩ := scalar_bound n p l
  refine ⟨B,bp,fun u m => ?_⟩
  let v := line d b k
  let g := diff u v
  have j := difference_weak m.1 n.1
  have y := (moment_of_scalar p (scalar_of_tail p (zonal_tail hd q p s))).1 _ _ j
  have height : Integrable (fun x => |g.1 x|^q) (sigma d) := by
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
      y.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have f : Integrable (fun x => u.1 x^2-v.1 x^2) (sigma d) :=
    m.1.1.integrable_sq.sub n.1.1.integrable_sq
  have i : Integrable (fun x => u.1 x^2-v.1 x^2+2*g.1 x^2) (sigma d) :=
    f.add (j.1.integrable_sq.const_mul 2)
  have r := integral_mono (rel_int hd k m) (show Integrable
    (fun x => u.1 x^2-v.1 x^2+2*g.1 x^2+B*|g.1 x|^q) (sigma d) from i.add (height.const_mul B)) (h u)
  rw [integral_add i (height.const_mul _),integral_add f (j.1.integrable_sq.const_mul _),
    integral_sub m.1.1.integrable_sq n.1.1.integrable_sq,integral_const_mul,integral_const_mul,
    m.2,show (∫ x, v.1 x^2 ∂sigma d)=1 from n.2,sub_self,zero_add] at r
  exact r

lemma size_bounds (v : SobolevPair d) : 0 ≤ mass v.1 ∧ mass v.1 ≤ size v :=
  ⟨integral_nonneg (fun _ => sq_nonneg _), le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))⟩

lemma high_moment (hd : 0 < d) (p : 2 < q) (s : (d:ℝ)*(q-2)<2*q) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : SobolevPair d, isWeakGradient u.1 u.2 → 0 < size u →
      momentQ q u ≤ B*size u^(q/2-1)*size u := by
  obtain ⟨B,h⟩ := unit_bound p (scalar_of_tail p (zonal_tail hd q p s))
  refine ⟨|B|+1,by positivity,fun u j a => ?_⟩
  let r := Real.sqrt (size u)
  have rp : 0 < r := Real.sqrt_pos.mpr a
  have e : size (rescale r⁻¹ u) ≤ 1 := by
    unfold size mass dirichletEnergy
    simp only [rescale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
    rw [← mul_add,inv_pow, show r^2=size u from Real.sq_sqrt a.le]
    exact (inv_mul_cancel₀ a.ne').le
  have t := h (rescale r⁻¹ u) (j.scale _) e
  simp only [rescale,abs_mul,abs_inv,abs_of_pos rp,Real.mul_rpow (inv_nonneg.mpr rp.le)
    (abs_nonneg _),Real.inv_rpow rp.le,integral_const_mul] at t
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos rp q)] at t
  rw [mul_assoc,← Real.rpow_add_one a.ne',sub_add_cancel]
  have g : r^q = size u^(q/2) := by
    rw [show r=Real.sqrt (size u) from rfl,Real.sqrt_eq_rpow,← Real.rpow_mul a.le]
    ring_nf
  rw [g,mul_comm] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (Real.rpow_nonneg a.le _))
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology

namespace Spectral.StabilityProof
open Gap
variable {d : ℕ} {u : SobolevPair d} {b k : ℝ}

lemma absorb {D r B m T F : ℝ} (hd : 0 ≤ D) (p : D < r) (bp : 0 < B) (a : 0 ≤ m)
    (j : r*m ≤ F + (D+1)/4*m^2) (l : T ≤ F+B*m) (s : (D+1)/4*m < (r-D)/2) :
    (r-D)/2/(1+r+B)*T ≤ F-D*m := by
  let e := (r-D)/2
  have ep : 0 < e := by unfold e; linarith
  have v : (D+e)*m ≤ F := by
    unfold e
    linarith [mul_le_mul_of_nonneg_right s.le a]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1+r+B)]
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ 1+r+B-e by unfold e; linarith)
  have f := mul_le_mul_of_nonneg_right (show 0 ≤ e*(1+e) by positivity) a
  have g := mul_le_mul_of_nonneg_left l ep.le
  unfold e at *
  linarith

lemma coercive (hd : 0 < d) (hk : k ≠ 0) (n : line d b k ∈ admissible d) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ admissible d,
      0 < mass (diff u (line d b k)).1 → size (diff u (line d b k)) < δ →
      c*mass (diff u (line d b k)).1 ≤ functional k u-minimumValue d k := by
  let q := 2+1/((d:ℝ)+1)
  have p : 2 < q := (subcritical_choice d).1
  have s : (d:ℝ)*(q-2)<2*q := (subcritical_choice d).2
  have l : q ≤ 3 := by
    have j : 1/((d:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    unfold q; linarith
  obtain ⟨B,hB,L⟩ := en_bound k d
  obtain ⟨v,hv⟩ := minimum_exists hd k
  let r := Gap.penalizedEnergy k v
  have hr : d < r := strict hd hk hv
  obtain ⟨C,hC,ambientSpace⟩ := remainder hd n p l s
  obtain ⟨N,hN,U⟩ := high_moment hd p s
  let c := (r-d)/2/(1+r+B)
  have dr : 0 < r := lt_trans (by positivity) hr
  have cp : 0 < c := by unfold c; exact div_pos (by linarith) (by positivity)
  have small : ∀ᶠ t : ℝ in 𝓝 0, (d+1:ℝ)/4*t < (r-d)/2 ∧
      (d:ℝ)/2*C*N*t^(q/2-1) < c/2 := by
    have a : 0 < q/2-1 := by linarith
    have j : Continuous (fun t : ℝ => (d:ℝ)/2*C*N*t^(q/2-1)) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr a.le))
    exact ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simp; linarith))).and (j.continuousAt.eventually
        (gt_mem_nhds (by simp [Real.zero_rpow a.ne']; linarith)))
  obtain ⟨δ,pδ,jδ⟩ := Metric.eventually_nhds_iff.mp small
  refine ⟨c/2,by positivity,δ,pδ,fun u hu a y => ?_⟩
  let g := diff u (line d b k)
  have h := difference_weak hu.1 n.1
  have t := (size_bounds g).2
  have tp := a.trans_le t
  obtain ⟨j,w⟩ := jδ (y:=size g) (by simpa [Real.dist_eq,abs_of_pos tp] using y)
  have f : form k g = form k u := form_diff hu.1 b k
  have R := cone (u:=g) hv h a
  change r * mass g.1 ≤ dirichletEnergy g.2 + (gapPotential k g.1 + Gap.penaltyScale d k * exponentialMoment k g.1 0 ^ 2) at R
  rw [penalty hu n,← add_assoc] at R
  have j' := (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (d+1:ℝ)/4)).trans_lt j
  have height := absorb (Nat.cast_nonneg d) hr hB a.le R (L g h) j'
  change c * size g ≤ form k g - _ at height
  rw [f] at height
  rw [deficit hd k hu]
  have er := (ambientSpace u hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left (U g h tp) hC.le) _)
  have m := mul_le_mul_of_nonneg_left er (by positivity : 0 ≤ (d:ℝ)/2)
  change _ ≤ form k u - _
  dsimp only [g] at *
  linarith [mul_le_mul_of_nonneg_right w.le tp.le,mul_le_mul_of_nonneg_left t cp.le]
end Spectral.StabilityProof
end

end TiltedSphere
