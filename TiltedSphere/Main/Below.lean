import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Compare powers with a shifted entropy integrand. Deduce the interpolation bound below two. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin

lemma curvature {q x : ℝ} (p : 1 < q) (r : q < 2) (h : 0 < x) :
    0 ≤ (2-q)*Real.log ((q-1)*x+(2-q)) + (q-1)*(x^(q-2)-1) := by
  let y := (q-1)*x+(2-q)
  have a : 0 < q-1 := by linarith
  have b : 0 < 2-q := by linarith
  have hy : 0 < y := by unfold y; positivity
  have u := Real.log_le_sub_one_of_pos (div_pos h hy)
  have v := Real.log_le_sub_one_of_pos (div_pos one_pos hy)
  rw [Real.log_div h.ne' hy.ne'] at u
  rw [Real.log_div one_ne_zero hy.ne', Real.log_one] at v
  have e : (q-1)*(x/y-1)+(2-q)*(1/y-1) = 0 := by
    field_simp
    unfold y
    ring
  have l : (q-1)*Real.log x ≤ Real.log y := by
    linarith only [e,mul_le_mul_of_nonneg_left u a.le,mul_le_mul_of_nonneg_left v b.le]
  rw [Real.rpow_def_of_pos h]
  change 0 ≤ (2-q)*Real.log y + _
  linarith only [mul_le_mul_of_nonneg_left l b.le,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log x*(q-2))) a.le]

def slopeB (q x : ℝ) :=
  (2-q)*((q-1)*x+(2-q))*Real.log ((q-1)*x+(2-q)) -
    (q-1)*(x-x^(q-1))

lemma slope_mono {q : ℝ} (p : 1 < q) (r : q < 2) :
    MonotoneOn (slopeB q) (Ioi 0) := by
  have a : 0 < q-1 := by linarith
  have b : 0 < 2-q := by linarith
  have der (x : ℝ) (h : 0 < x) :
      HasDerivAt (slopeB q) ((q-1)*((2-q)*Real.log ((q-1)*x+(2-q)) +
        (q-1)*(x^(q-2)-1))) x := by
    have e := ((hasDerivAt_id' x).const_mul (q-1)).add_const (2-q)
    have y : 0 < (q-1)*x+(2-q) := by positivity
    have t := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl h.ne')
    unfold slopeB
    convert ((e.const_mul (2-q)).mul (e.log y.ne')).sub
      (((hasDerivAt_id' x).sub t).const_mul (q-1)) using 1
    rw [show q-1-1 = q-2 by ring]
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(der x (interior_subset hx)).deriv]
    exact mul_nonneg a.le (curvature p r (interior_subset hx))

set_option maxHeartbeats 800000 in
lemma scalar {q x : ℝ} (p : 1 < q) (r : q < 2) (h : 0 ≤ x) :
    (q-1)^2*(x^2-1-2/q*(x^q-1)) ≤
    (2-q)*(((q-1)*x+(2-q))^2*Real.log (((q-1)*x+(2-q))^2)
      - ((q-1)*x+(2-q))^2+1)/2 := by
  let y := fun t : ℝ => (q-1)*t+(2-q)
  let F := fun t : ℝ => (2-q)*((y t)^2*Real.log (y t)-(y t)^2/2+1/2) -
    (q-1)^2*(t^2-1-2/q*(t^q-1))
  have a : 0 < q-1 := by linarith
  have b : 0 < 2-q := by linarith
  have hq : 0 < q := by linarith
  have Y (t) (ht : 0 ≤ t) : 0 < y t := by unfold y; positivity
  have C : ContinuousOn F (Ici 0) := by
    have CY : Continuous y := by unfold y; fun_prop
    have L := CY.continuousOn.log (s:=Ici 0) (fun t ht => (Y t ht).ne')
    have P := (Real.continuous_rpow_const hq.le).continuousOn (s:=Ici 0)
    unfold F
    fun_prop
  have D (t) (ht : 0 < t) : HasDerivAt F (2*(q-1)*slopeB q t) t := by
    have e : HasDerivAt y (q-1) t := by
      simpa only [y,mul_one] using ((hasDerivAt_id' t).const_mul (q-1)).add_const (2-q)
    have u := Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.ne')
    have j := (Y t ht.le).ne'
    unfold F
    convert (((((e.pow 2).mul (e.log j)).sub ((e.pow 2).div_const 2)).add_const
      (1/2)).const_mul (2-q)).sub ((((hasDerivAt_id' t).pow 2).sub_const 1).sub
        ((u.sub_const 1).const_mul (2/q)) |>.const_mul ((q-1)^2)) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    unfold slopeB
    dsimp [y] at *
    field_simp
    ring
  have s : slopeB q 1 = 0 := by simp [slopeB,show q-1+(2-q) = 1 by ring]
  have height : F 1 = 0 := by simp [F,y,show q-1+(2-q) = 1 by ring]
  have m := slope_mono p r
  have g : 0 ≤ F x := by
    rcases lt_trichotomy x 1 with l|l|l
    · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F _ l
        (C.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr h))) (fun t ht => D t (h.trans_lt ht.1))
      have w := m (h.trans_lt ht.1) (show (0:ℝ) < 1 by norm_num) ht.2.le
      linarith [((eq_div_iff (sub_pos.mpr l).ne').mp e),
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ 2*(q-1) by positivity) (w.trans_eq s)) (sub_pos.mpr l).le]
    · exact l.symm ▸ height.ge
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F _ l
      (C.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))) (fun t ht => D t ((show (0:ℝ) < 1 by norm_num).trans ht.1))
    have w := m (show (0:ℝ) < 1 by norm_num) ((show (0:ℝ) < 1 by norm_num).trans ht.1) ht.1.le
    linarith [((eq_div_iff (sub_pos.mpr l).ne').mp e),
      mul_nonneg (mul_nonneg (show 0 ≤ 2*(q-1) by positivity) (s.ge.trans w)) (sub_pos.mpr l).le]
  rw [Real.log_pow]
  dsimp [F,y] at g
  push_cast
  linarith

instance lawProb (d : ℕ) (k : ℝ) : IsProbabilityMeasure (tiltedLaw d k) := by
  rw [isProbabilityMeasure_iff_real]
  simpa [exponentialMode,integral_const] using line_mass d 1 k 0 (.inl rfl)

lemma integrated {d : ℕ} {k q : ℝ} (p : 1 < q) (r : q < 2)
    (u : unitSphere d → ℝ) (hu : ∀ x, 0 ≤ u x)
    (i : Integrable (fun x => u x ^ 2) (tiltedLaw d k))
    (j : Integrable (fun x => u x ^ q) (tiltedLaw d k))
    (y : unitSphere d → ℝ) (hy : ∀ x, y x = (q-1)*u x+(2-q))
    (l : Integrable (fun x => y x ^ 2) (tiltedLaw d k))
    (m : Integrable (fun x => y x ^ 2 * Real.log (y x ^ 2)) (tiltedLaw d k))
    (n : (∫ x, y x ^ 2 ∂tiltedLaw d k) = 1) :
    (q-1)^2*((∫ x, u x ^ 2 ∂tiltedLaw d k) - (∫ x, u x ^ q ∂tiltedLaw d k)^(2/q))
      ≤ (2-q)*entropy (tiltedLaw d k) (fun x => y x ^ 2)/2 := by
  have c := integrable_const (μ:=tiltedLaw d k) (1:ℝ)
  have e := integral_mono (((i.sub c).sub ((j.sub c).const_mul (2/q))).const_mul ((q-1)^2))
    ((((m.sub l).add c).const_mul (2-q)).div_const 2) (fun x => by
      simpa only [Pi.sub_apply,Pi.add_apply,hy] using scalar p r (hu x))
  simp only [Pi.sub_apply,Pi.add_apply] at e
  erw [integral_const_mul,integral_sub (i.sub c) ((j.sub c).const_mul (2/q)),
    integral_sub i c,integral_const_mul,integral_sub j c,integral_div,
    integral_const_mul,integral_add (m.sub l) c,integral_sub m l,n,
    integral_const,probReal_univ,one_smul] at e
  have a : 0 ≤ ∫ x, u x ^ q ∂tiltedLaw d k :=
    integral_nonneg fun x => Real.rpow_nonneg (hu x) _
  have t := one_add_mul_self_le_rpow_one_add (s:=(∫ x, u x ^ q ∂tiltedLaw d k)-1)
    (by linarith) (p:=2/q) ((one_le_div (by linarith : 0 < q)).mpr r.le)
  simp only [add_sub_cancel] at t
  unfold entropy
  rw [n,Real.log_one,mul_zero,sub_zero]
  linarith only [e,mul_le_mul_of_nonneg_left t (sq_nonneg (q-1))]

lemma normalize_shift {d : ℕ} {k b : ℝ} {f : unitSphere d → ℝ}
    (i : Integrable f (tiltedLaw d k)) (j : Integrable (fun x => f x ^ 2) (tiltedLaw d k))
    (h : 0 < ∫ x, f x ^ 2 ∂tiltedLaw d k) (p : 0 < b) (r : b < 1) :
    ∃ s : ℝ, 0 < s ∧ (∫ x, (s*f x+b)^2 ∂tiltedLaw d k) = 1 := by
  let A := ∫ x, f x ^ 2 ∂tiltedLaw d k
  let B := b * ∫ x, f x ∂tiltedLaw d k
  let D := B^2+A*(1-b^2)
  have ha : 0 < A := h
  have hb : 0 < 1-b^2 := by nlinarith
  have hd : B^2 < D := lt_add_of_pos_right _ (mul_pos ha hb)
  have e := Real.sq_sqrt ((sq_nonneg B).trans hd.le)
  let s := (Real.sqrt D - B)/A
  have hs : 0 < s := div_pos (sub_pos.mpr (by nlinarith [Real.sqrt_nonneg D])) ha
  refine ⟨s,hs,?_⟩
  simp_rw [show ∀ x, (s*f x+b)^2 = s^2*f x^2 + (2*s*b)*f x + b^2 from
    fun x => by ring]
  erw [integral_add ((j.const_mul (s^2)).add (i.const_mul (2*s*b))) (integrable_const _),
    integral_add (j.const_mul _) (i.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have w : s*A+B = Real.sqrt D := by unfold s; field_simp; ring
  have u := congrArg (fun height : ℝ => height^2) w
  dsimp only at u
  rw [e] at u
  apply mul_left_cancel₀ ha.ne'
  unfold D B at u
  change A * (s^2*A + _ + _) = _
  linarith only [u]

lemma weighted {d : ℕ} {f : unitSphere d → ℝ} (k : ℝ) (i : Integrable f (sigma d)) :
    Integrable f (tiltedLaw d k) := by
  have c := (weight_cont d k).div_const (partitionFunction d k)
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  unfold tiltedLaw
  rw [integrable_withDensity_iff_integrable_smul' c.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (partition_function_pos _ _).le),smul_eq_mul]
  exact i.bdd_mul c.aestronglyMeasurable (ae_of_all _ fun x => h x (mem_univ _))

lemma shift {d : ℕ} (hd : 0 < d) {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
    (h : isWeakGradient f G) (s b k : ℝ) :
    ∃ V, isWeakGradient (fun x => s*|f x|+b) V ∧
      (∫ x, ‖V x‖^2 ∂tiltedLaw d k) ≤ s^2*(∫ x, ‖G x‖^2 ∂tiltedLaw d k) := by
  have c : isWeakGradient (fun _ : unitSphere d => 1) (fun _ => 0) := by
    have e := smooth_weak_gradient d (Function.const (ambientSpace d) (1:ℝ)) contDiff_const
    have height : tangentGradient (Function.const (ambientSpace d) (1:ℝ)) = fun _ => 0 := by
      funext x
      unfold tangentGradient
      rw [gradient_const]
      simp
    rw [height] at e
    exact e
  have w := ((weak_gradient_modulus hd _ _ h).scale s).linear c b
  let V := fun x => s • (polarity (f x) • G x)
  have v : isWeakGradient (fun x => s*|f x|+b) V := by simpa [V] using w
  refine ⟨V,v,?_⟩
  rw [← integral_const_mul]
  apply integral_mono (weighted k v.2.1.norm.integrable_sq)
    ((weighted k h.2.1.norm.integrable_sq).const_mul _)
  intro x
  dsimp only [V,polarity]
  split_ifs <;> simp [norm_smul,mul_pow,sq_abs]; positivity

lemma scale_diff {d : ℕ} (f : unitSphere d → ℝ) (k : ℝ) {q t : ℝ} (p : 0 < q) (h : 0 < t) :
    (∫ x, (t*|f x|)^2 ∂tiltedLaw d k) - (∫ x, (t*|f x|)^q ∂tiltedLaw d k)^(2/q) =
    t^2*((∫ x, f x ^ 2 ∂tiltedLaw d k) - (∫ x, |f x|^q ∂tiltedLaw d k)^(2/q)) := by
  simp_rw [mul_pow,sq_abs,Real.mul_rpow h.le (abs_nonneg _)]
  rw [integral_const_mul,integral_const_mul,Real.mul_rpow (Real.rpow_nonneg h.le _)
    (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (f x)) q)),
    ← Real.rpow_mul h.le,mul_div_cancel₀ _ p.ne',Real.rpow_two,mul_sub]

lemma cancel_b {q s D A B T I J : ℝ} (hd : 0 ≤ D) (r : q < 2) (h : 0 < s)
    (u : s^2*(A-B) ≤ (2-q)*T/2) (v : D*T ≤ 2*I) (w : I ≤ s^2*J) :
    D/(q-2)*(B-A) ≤ J := by
  have b : 0 < 2-q := by linarith
  rw [div_mul_eq_mul_div,div_le_iff_of_neg (by linarith : q-2 < 0)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [mul_le_mul_of_nonneg_left u hd,
    mul_le_mul_of_nonneg_left v b.le,mul_le_mul_of_nonneg_left w b.le]

lemma power_bound {x q : ℝ} (p : 0 < q) (r : q ≤ 2) :
    ‖|x| ^ q‖ ≤ 1 + x^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
  rcases le_total |x| 1 with h|h
  · have l := Real.rpow_le_rpow (abs_nonneg x) h p.le
    rw [Real.one_rpow] at l
    linarith [sq_nonneg x]
  have l := Real.rpow_le_rpow_of_exponent_le h r
  rw [Real.rpow_two,sq_abs] at l
  linarith

lemma power_int {d : ℕ} {k q : ℝ} {f : unitSphere d → ℝ} (p : 0 < q) (r : q ≤ 2)
    (i : Integrable (fun x => f x ^ 2) (tiltedLaw d k))
    (h : AEStronglyMeasurable f (tiltedLaw d k)) :
    Integrable (fun x => |f x| ^ q) (tiltedLaw d k) := by
  apply ((integrable_const (1:ℝ)).add i).mono'
  · exact (Real.continuous_rpow_const p.le).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable h)
  exact ae_of_all _ fun x => power_bound p r

set_option maxHeartbeats 800000 in
theorem interior_b {d : ℕ} {k q : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    (p : 1 < q) (r : q < 2) (f G) (hf : @isWeakGradient d f G) : beck k q f G := by
  have a : 0 < q-1 := by linarith
  have pq : 0 < q := by linarith
  have i := weighted k hf.1.integrable_sq
  by_cases h : 0 < ∫ x, f x ^ 2 ∂tiltedLaw d k
  · have j := weighted k (hf.1.integrable (by norm_num)).abs
    obtain ⟨s,hs,n⟩ := normalize_shift j (by simpa only [sq_abs] using i)
      (by simpa only [sq_abs] using h) (by linarith : 0 < 2-q) (by linarith)
    let t := s/(q-1)
    have ht : 0 < t := div_pos hs a
    have e : (q-1)*t = s := mul_div_cancel₀ _ a.ne'
    obtain ⟨V,v,w⟩ := shift hd hf s (2-q) k
    have m := ((weak_gradient_modulus hd _ _ hf).scale t)
    have l := weighted k m.1.integrable_sq
    have u (x) : 0 ≤ t*|f x| := by positivity
    have o := power_int pq r.le l (j.const_mul t).aestronglyMeasurable
    simp_rw [abs_of_nonneg (u _)] at o
    have g := integrated p r _ u l o _ (fun x => by rw [← mul_assoc,e])
      (weighted k v.1.integrable_sq) (weighted k (log_int hd v)) n
    rw [scale_diff f k pq ht,← mul_assoc,← mul_pow,e] at g
    have height := (sharp_log_sobolev hd hk).1 _ _ v
    unfold weakGap at height
    exact cancel_b (Nat.cast_nonneg d) r hs g (sub_nonneg.mp height) w
  unfold beck
  apply le_trans _ (integral_nonneg (fun _ => sq_nonneg _))
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (by linarith)
  exact sub_nonneg.mpr ((le_of_not_gt h).trans (Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (f x)) q) _))
end Spin
end

section
open MeasureTheory Set

namespace Spin

open Filter Topology
theorem below {d : ℕ} {k q : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    (hq : 1 ≤ q) (h2 : q < 2) (f G) (hf : @isWeakGradient d f G) : beck k q f G := by
  rcases hq.eq_or_lt with e|e
  · subst q
    have i := weighted k hf.1.integrable_sq
    have j := weighted k (hf.1.integrable (by norm_num))
    have R : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have U : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t ∧ t < 2 :=
      Eventually.and (eventually_mem_nhdsWithin) (R.eventually (gt_mem_nhds (by norm_num)))
    have L : Tendsto (fun t : ℝ => ∫ x, |f x|^t ∂tiltedLaw d k) (𝓝[>] 1)
        (𝓝 (∫ x, |f x|^(1:ℝ) ∂tiltedLaw d k)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => 1+f x^2)
      · filter_upwards [U] with t ht
        exact (power_int (by linarith [ht.1] : 0 < t) ht.2.le i j.aestronglyMeasurable).1
      · filter_upwards [U] with t ht
        exact ae_of_all _ fun x => power_bound (by linarith [ht.1]) ht.2.le
      · exact (integrable_const _).add i
      exact ae_of_all _ fun x => tendsto_const_nhds.rpow R (.inr (by norm_num))
    have P := L.rpow ((tendsto_const_nhds (x:=(2:ℝ))).div R (by norm_num)) (.inr (by norm_num))
    have T := ((tendsto_const_nhds (x:=(d:ℝ))).div (R.sub_const 2) (by norm_num)).mul
      (P.sub_const (∫ x, f x^2 ∂tiltedLaw d k))
    exact le_of_tendsto T (U.mono fun t ht => interior_b hd hk ht.1 ht.2 f G hf)
  exact interior_b hd hk e h2 f G hf
end Spin
end

end TiltedSphere
