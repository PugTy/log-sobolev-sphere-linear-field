import TiltedSphere.Analysis.Compactness

/-! Estimate successive cap averages in subcritical Lᵠ norms. Sum their differences to prove the uniform approximation estimate and compactness. -/

noncomputable section
namespace TiltedSphere

section
lemma ratio_square {d : ℕ} {x : ℝ} (p : 0 < x) :
    ((x+d)/(x+d/2))^2 ≤ ((x+1)/x)^d := by
  rw [show (x+1)/x = 1+1/x by field_simp]
  have j : 0 < 1/x := by positivity
  refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ 1/x by linarith) d)
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (show 0 ≤ x + d by positivity)]

lemma quad_pair {A B P : ℝ} (a : 0 ≤ A) (h : ∀ s : ℝ, 2*s*P ≤ s^2*A+B) :
    P^2 ≤ A*B := by
  rcases a.eq_or_lt with z|p
  · subst A
    by_cases w : P = 0
    · simp [w]
    have j := h ((B+1)/P)
    rw [mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ w] at j
    linarith [h 0]
  have j := h (P/A)
  field_simp at j
  linarith
end

section
lemma scale_squared {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    capScale d n ^ 2 ≤ 4 * (n:ℝ)^d := by
  induction n, hn using Nat.le_induction with
  | base =>
    have p : 0 < (d:ℝ) := by exact_mod_cast hd
    norm_num [capScale]
    field_simp
    norm_num
  | succ n hn ih =>
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [capScale,mul_div_assoc,mul_pow,Nat.cast_succ]
    refine (mul_le_mul ih (ratio_square p) (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ p.ne']

lemma sharp_scale {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    capScale d n ≤ 2 * (n:ℝ)^((d:ℝ)/2) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (2 * (n:ℝ)^((d:ℝ)/2))^2 = 4*(n:ℝ)^d := by
    rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^((d:ℝ)/2)),← Real.rpow_mul p.le]
    norm_num
  nlinarith [scale_squared hd hn,show 0 ≤ 2*(n:ℝ)^((d:ℝ)/2) by positivity]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma component_int (h : isWeakGradient f G) (a : unitSphere d) :
    Integrable (fun y => ⟪G y,a.val⟫) (sigma d) := by
  refine (h.2.1.integrable (by norm_num)).mono
    (h.2.1.1.inner aestronglyMeasurable_const) (ae_of_all _ fun x => ?_)
  simpa using norm_inner_le_norm (𝕜 := ℝ) (G x) a.val

lemma component_step (hd : 0 < d) (h : isWeakGradient f G) (a : unitSphere d) (n : ℕ) :
    capAverage (fun y => ⟪G y,a.val⟫) n a =
      (2*(n:ℝ)+d)*(capAverage f (n+1) a - capAverage f n a) := by
  have i := h.1.integrable (by norm_num)
  have e : moment a (fun y => ⟪G y,a.val⟫) n =
      2*((n:ℝ)+d)*moment a f (n+1) - (2*(n:ℝ)+d)*moment a f n := by
    have j := h.2.2.2 a.val (fun y => cap a y ^ n)
      (by unfold cap; exact ((contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).div_const _).pow _)
    unfold moment
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub ((moment_int a i _).const_mul _) ((moment_int a i _).const_mul _)]
    refine Eq.trans ?_ (j.trans ?_)
    · apply integral_congr_ae
      filter_upwards with x
      exact mul_comm _ _
    apply integral_congr_ae
    filter_upwards with x
    rw [cap_radial,pow_succ]
    unfold cap
    ring
  unfold capAverage
  rw [e,capScale]
  have p : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp

lemma chord_young (a y : unitSphere d) (v : ambientSpace d) (t : ⟪v,y.val⟫ = 0) (s : ℝ) :
    2*s*⟪v,a.val⟫ ≤ s^2*(4*(1-cap a y.val)) + ‖v‖^2 := by
  have l := sq_nonneg ‖v - s • (a.val-y.val)‖
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_right,t,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real] at l
  simp only [norm_eq_of_mem_sphere,real_inner_comm y.val a.val] at l
  unfold cap
  linarith
end

section
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma avg_young (hd : 0 < d) (h : isWeakGradient f G) (a : unitSphere d) (n : ℕ) (s : ℝ) :
    2*s*capAverage (fun y => ⟪G y,a.val⟫) n a ≤
    s^2*(2*d/((n:ℝ)+d)) + capAverage (fun y => ‖G y‖^2) n a := by
  let c := fun x : unitSphere d => 4*s^2 + (-4*s^2)*cap a x.val
  have i : Integrable c (sigma d) :=
    (integrable_const _).add ((cap_int a).const_mul _)
  have e : capAverage c n a = s^2*(2*d/((n:ℝ)+d)) := by
    unfold c
    rw [avg_affine hd (cap_int a),avg_cap hd]
    have p : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
    ring
  rw [← e]
  unfold capAverage moment
  rw [mul_left_comm (2*s),← mul_add,← integral_const_mul,
    ← integral_add (moment_int a i n) (moment_int a h.2.1.norm.integrable_sq n)]
  apply mul_le_mul_of_nonneg_left _ (cap_scale_pos hd n).le
  apply integral_mono_ae ((moment_int a (component_int h a) n).const_mul _)
    ((moment_int a i n).add (moment_int a h.2.1.norm.integrable_sq n))
  filter_upwards [h.2.2.1] with y hy
  simp only [Pi.add_apply,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (cap_range a y).1 _)
  unfold c
  linarith [chord_young a y (G y) hy s]

lemma gradient_square (hd : 0 < d) (h : isWeakGradient f G) (a : unitSphere d) (n : ℕ) :
    ((2*(n:ℝ)+d)*(capAverage f (n+1) a - capAverage f n a))^2 ≤
      2*d/((n:ℝ)+d) * capAverage (fun y => ‖G y‖^2) n a := by
  rw [← component_step hd h]
  exact quad_pair (by positivity) (avg_young hd h a n)

lemma local_bounds (hd : 0 < d) (h : isWeakGradient f G) (a : unitSphere d) (n : ℕ) :
    0 ≤ capAverage (fun y => ‖G y‖^2) n a ∧
    capAverage (fun y => ‖G y‖^2) n a ≤ capScale d n * dirichletEnergy G := by
  have p := cap_scale_pos hd n
  constructor
  · exact mul_nonneg p.le (integral_nonneg fun y =>
      mul_nonneg (sq_nonneg _) (pow_nonneg (cap_range a y).1 _))
  apply mul_le_mul_of_nonneg_left _ p.le
  exact integral_mono (moment_int a h.2.1.norm.integrable_sq n) h.2.1.norm.integrable_sq
    fun y => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (cap_range a y).1 (cap_range a y).2)
end

section
def slope (d : ℕ) (q : ℝ) : ℝ := -3/2 + d*(q-2)/(4*q)

lemma power_step {d : ℕ} {x M z W q : ℝ} (p : 0 < x) (m : 0 < M) (hq : 2 < q)
    (u : W ≤ x ^ ((d:ℝ)/2))
    (h : z^2 ≤ M^2 * x ^ (-(3:ℝ)) * W) :
    ‖z‖ ^ q ≤ (M * x ^ slope d q) ^ q * W := by
  let t : ℝ := -3/2+(d:ℝ)/4
  have b : |z| ≤ M * x ^ t := by
    have e : (M*x^t)^2 = M^2 * x ^ (-(3:ℝ)) * x ^ ((d:ℝ)/2) := by
      rw [mul_pow,← Real.rpow_natCast (x^t),← Real.rpow_mul p.le,mul_assoc,← Real.rpow_add p]
      congr 2
      unfold t
      push_cast
      ring
    have a := h.trans (mul_le_mul_of_nonneg_left u (by positivity))
    rw [← e] at a
    nlinarith [sq_abs z,abs_nonneg z,show 0 ≤ M*x^t by positivity]
  have e : (M*x^t) ^ (q-2) * (M^2 * x ^ (-(3:ℝ))) = (M*x^slope d q) ^ q := by
    rw [Real.mul_rpow m.le (by positivity),Real.mul_rpow m.le (Real.rpow_nonneg p.le (slope d q)),
      ← Real.rpow_mul p.le,← Real.rpow_mul p.le,
      mul_mul_mul_comm,← Real.rpow_two,← Real.rpow_add m,← Real.rpow_add p,sub_add_cancel]
    congr 2
    unfold t slope
    have : 0 < q := by linarith
    field_simp
    ring
  rw [Real.norm_eq_abs,← e,mul_assoc]
  conv => lhs; rw [← sub_add_cancel q 2,Real.rpow_add' (abs_nonneg _) (by linarith),Real.rpow_two,sq_abs]
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) b (by linarith)) h
    (sq_nonneg _) (by positivity)
end

section
open MeasureTheory

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d} {C q : ℝ} {n : ℕ}

lemma divide_gradient {D x z B : ℝ} (p : 0 < x) (r : 0 < D) (c : 0 < C)
    (h : ((2*x+D)*z)^2 ≤ 2*D/(x+D)*B) :
    z^2 ≤ (Real.sqrt (D*C))^2 * x ^ (-(3:ℝ)) * (B/(2*C)) := by
  rw [Real.sq_sqrt (by positivity),Real.rpow_neg p.le,show x ^ (3:ℝ) = x^3 by norm_cast]
  rw [mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have j : 4*x^3*z^2 ≤ 2*D*B := by
    refine le_trans ?_ h
    calc
      _ = ((2*x)^2*z^2)*x := by ring
      _ ≤ _ := by gcongr <;> linarith
  field_simp
  linarith

def energyWeight (G : unitSphere d → ambientSpace d) (C : ℝ) (n : ℕ) (x : unitSphere d) :=
  capAverage (fun y => ‖G y‖^2) n x / (2*C)

lemma weight_mass (hd : 0 < d) (h : isWeakGradient f G) (c : 0 < C) (b : dirichletEnergy G ≤ C) (n : ℕ) :
    Integrable (energyWeight G C n) (sigma d) ∧ (∫ x, energyWeight G C n x ∂sigma d) ≤ 1 := by
  have i := h.2.1.norm.integrable_sq
  refine ⟨(cont_int (avg_cont i n)).div_const _,?_⟩
  have e := avg_swap i (integrable_const (1:ℝ)) n
  simp only [one_mul,avg_one hd,mul_one] at e
  unfold energyWeight
  rw [integral_div,e,div_le_iff₀ (by positivity)]
  change dirichletEnergy G ≤ _
  linarith

lemma step_density (hd : 0 < d) (h : isWeakGradient f G) (c : 0 < C) (b : dirichletEnergy G ≤ C)
    (p : 2 < q) (hn : 0 < n) (a : unitSphere d) :
    ‖capAverage f (n+1) a - capAverage f n a‖^q ≤
      (Real.sqrt (d*C) * (n:ℝ)^slope d q)^q * energyWeight G C n a := by
  obtain ⟨_,u⟩ := local_bounds hd h a n
  have e : 0 ≤ dirichletEnergy G := integral_nonneg fun _ => sq_nonneg _
  have j := u.trans (mul_le_mul (sharp_scale hd hn) b e (by positivity))
  unfold energyWeight
  apply power_step (by positivity) (by positivity) p _
    (divide_gradient (by positivity) (by positivity) c (gradient_square hd h a n))
  rw [div_le_iff₀ (by positivity)]
  linarith
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

theorem summable_rate {d : ℕ} {q : ℝ} (p : 2 < q) (sub : (d:ℝ)*(q-2) < 2*q) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-(3:ℝ)/2 + d*(q-2)/(4*q))) := by
  rw [Real.summable_nat_rpow]
  have h : 0 < 4*q := by linarith
  have l : (d:ℝ)*(q-2)/(4*q) < 1/2 := (div_lt_iff₀ h).mpr (by linarith)
  linarith
end

section
open MeasureTheory Filter Topology

variable {d n : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d} {C q : ℝ}

def meanClass (q : ℝ) (i : Integrable f (sigma d)) (n : ℕ) :
    Lp ℝ (ENNReal.ofReal q) (sigma d) :=
  ((avg_cont i n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp _

lemma mean_rep (q : ℝ) (i : Integrable f (sigma d)) (n : ℕ) :
    ⇑(meanClass q i n) =ᵐ[sigma d] capAverage f n :=
  MemLp.coeFn_toLp _

lemma step_distance [Fact (1 ≤ ENNReal.ofReal q)] (hd : 0 < d) (h : isWeakGradient f G)
    (i : Integrable f (sigma d)) (c : 0 < C) (b : dirichletEnergy G ≤ C) (p : 2 < q) (hn : 0 < n) :
    dist (meanClass q i n) (meanClass q i (n+1)) ≤ Real.sqrt (d*C) * (n:ℝ)^slope d q := by
  let R := Real.sqrt (d*C) * (n:ℝ)^slope d q
  have pq : 0 < q := by linarith
  have r : 0 ≤ R := by unfold R; positivity
  obtain ⟨w,m⟩ := weight_mass hd h c b n
  have l : (∫ x, ‖(capAverage f (n+1) - capAverage f n) x‖ ^ q ∂sigma d) ≤ R^q := by
    refine le_trans (integral_mono_of_nonneg
      (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (w.const_mul (R^q)) (ae_of_all _ (step_density hd h c b p hn))) ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (by positivity) m
  have j : MemLp (capAverage f (n+1) - capAverage f n) (ENNReal.ofReal q) (sigma d) :=
    ((avg_cont i _).sub (avg_cont i _)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_comm,Lp.dist_def,eLpNorm_congr_ae ((mean_rep q i _).sub (mean_rep q i _)),
    j.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal pq.le]
  have z : 0 ≤ ∫ x, ‖(capAverage f (n+1) - capAverage f n) x‖ ^ q ∂sigma d :=
    integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (by positivity)]
  have t := Real.rpow_le_rpow z l (by positivity : 0 ≤ q⁻¹)
  rwa [← Real.rpow_mul r,mul_inv_cancel₀ pq.ne',Real.rpow_one] at t

def rate (d : ℕ) (C q : ℝ) (n : ℕ) := Real.sqrt (d*C) * ((n:ℝ)+1)^slope d q

lemma rate_sum (d : ℕ) (C : ℝ) (p : 2 < q) (s : (d:ℝ)*(q-2) < 2*q) :
    Summable (rate d C q) := by
  have a := (summable_nat_add_iff 1).mpr (summable_rate p s)
  simpa only [Nat.cast_add,Nat.cast_one,slope] using a.mul_left (Real.sqrt (d*C))
end

section
open MeasureTheory Filter Topology Set

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ENNReal} [hp : Fact (1 ≤ p)]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
lemma test_distance (u v : Lp ℝ p μ) {g : X → ℝ} (m : AEStronglyMeasurable g μ)
    {C : ℝ} (c : 0 ≤ C) (b : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    ‖(∫ x, g x * u x ∂μ) - ∫ x, g x * v x ∂μ‖ ≤ C * dist u v := by
  have i := (Lp.memLp u).integrable hp.out
  have j := (Lp.memLp v).integrable hp.out
  rw [← integral_sub (i.bdd_mul m b) (j.bdd_mul m b)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_of_norm_le ((i.sub j).norm.const_mul C) ?_).trans ?_
  · filter_upwards [b] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [integral_const_mul,integral_norm_eq_lintegral_enorm (i.sub j).1,
    ← eLpNorm_one_eq_lintegral_enorm,Lp.dist_def]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    ((Lp.memLp u).sub (Lp.memLp v)).2.ne (eLpNorm_le_eLpNorm_of_exponent_le hp.out (i.sub j).1)) c

lemma test_tendsto {u : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ}
    (t : Tendsto u atTop (𝓝 v)) {g : X → ℝ} (h : Continuous g) :
    Tendsto (fun n => ∫ x, g x * u n x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)) := by
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => test_distance (u n) v h.aestronglyMeasurable (abs_nonneg C)
      (ae_of_all _ fun x => (b x (mem_univ _)).trans (le_abs_self _))) ?_
  simpa using (tendsto_iff_dist_tendsto_zero.mp t).const_mul |C|
end

section
open MeasureTheory Filter Topology
open scoped Manifold

variable {d : ℕ} {f : unitSphere d → ℝ} {C q : ℝ} {G : unitSphere d → ambientSpace d}
    [hp : Fact (1 ≤ ENNReal.ofReal q)]

lemma mean_identify (hd : 0 < d) (i : Integrable f (sigma d))
    {v : Lp ℝ (ENNReal.ofReal q) (sigma d)}
    (t : Tendsto (fun n => meanClass q i (n+1)) atTop (𝓝 v)) :
    f =ᵐ[sigma d] ⇑v := by
  have iv := (Lp.memLp v).integrable hp.out
  apply ae_eq_of_integral_contMDiff_smul_eq (𝓡 d) i.locallyIntegrable iv.locallyIntegrable
  intro φ c _
  have j := cont_int c.continuous
  have l := (test_limit i c.continuous (avg_cont j) (cap_approx hd c.continuous)).comp
    (tendsto_add_atTop_nat 1)
  simp only [smul_eq_mul]
  simp_rw [mul_comm (φ _) (f _)]
  refine tendsto_nhds_unique l ((test_tendsto t c.continuous).congr ?_)
  intro n
  simp only [Function.comp_apply]
  rw [← avg_swap i j]
  apply integral_congr_ae
  filter_upwards [mean_rep q i (n+1)] with x hx
  rw [hx]

lemma mean_tail (hd : 0 < d) (h : isWeakGradient f G) (c : 0 < C) (b : dirichletEnergy G ≤ C)
    (p : 2 < q) (s : (d:ℝ)*(q-2) < 2*q) (n : ℕ) :
    eLpNorm (f - capAverage f (n+1)) (ENNReal.ofReal q) (sigma d) ≤
      ENNReal.ofReal (∑' j, rate d C q (n+j)) := by
  have i := h.1.integrable (by norm_num)
  let u := fun n : ℕ => meanClass q i (n+1)
  have a (k : ℕ) : dist (u k) (u k.succ) ≤ rate d C q k := by
    simpa only [u,rate,Nat.cast_succ] using step_distance hd h i c b p (Nat.succ_pos k)
  have r := rate_sum d C p s
  obtain ⟨v,t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (r.of_nonneg_of_le (fun _ => dist_nonneg) a))
  have e := mean_identify hd i t
  have j := dist_le_tsum_of_dist_le_of_tendsto _ a r t n
  rw [dist_comm] at j
  rw [eLpNorm_congr_ae (e.sub (mean_rep q i (n+1)).symm),← Lp.edist_def,edist_dist]
  exact ENNReal.ofReal_le_ofReal j
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma bump_avg (f : unitSphere d → ℝ) (n : ℕ) (x : unitSphere d) :
    (∫ y : unitSphere d, capScale d n / 2^n * zonalPower x n y.val * f y ∂sigma d) = capAverage f n x := by
  unfold capAverage moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold zonalPower cap
  rw [real_inner_comm,div_pow]
  ring

theorem zonal_tail (hd : 0 < d) (q : ℝ)
    (p : 2 < q) (sub : (d:ℝ)*(q-2) < 2*q) : zonalTail d q := by
  intro C ε e
  haveI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith)⟩
  have t := tendsto_sum_nat_add (rate d (1+|C|) q)
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds e)).exists
  refine ⟨n+1,capScale d (n+1)/2^(n+1),fun f G h b => ?_⟩
  have l : dirichletEnergy G ≤ 1 + |C| := by
    have j : 0 ≤ ∫ x, f x ^ 2 ∂sigma d := integral_nonneg fun _ => sq_nonneg _
    linarith [le_abs_self C]
  simp_rw [bump_avg]
  refine (mean_tail hd h (by positivity) l p sub n).trans_lt (ENNReal.ofReal_lt_ofReal_iff e |>.mpr ?_)
  simpa only [add_comm n] using hn

theorem rellich_compactness (hd : 0 < d) : rellich d :=
  (both_of_tail hd 0 (zonal_tail hd)).1

theorem perturbation_estimates (hd : 0 < d) (k : ℝ) : perturbationEstimates d k :=
  (both_of_tail hd k (zonal_tail hd)).2
end

end TiltedSphere
