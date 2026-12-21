import TiltedSphere.Analysis.Density

/-! Control entropy by a subcritical moment and pass to a weak limit of gradient fields. Reduce compactness of the constrained pairs to a uniform approximation estimate. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem moving_bound {F e : ℕ → X → ℝ} {f b : X → ℝ}
    (m : ∀ i, AEStronglyMeasurable (F i) μ) (mf : Integrable f μ)
    (ib : Integrable b μ) (ie : ∀ i, Integrable (e i) μ)
    (ne : ∀ i x, 0 ≤ e i x)
    (le : ∀ i x, ‖F i x - f x‖ ≤ b x + e i x)
    (t : Tendsto (fun i => ∫ x, e i x ∂μ) atTop (𝓝 0))
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let D := fun i x => max (‖F i x - f x‖ - e i x) 0
  have pm (i) : AEStronglyMeasurable (D i) μ :=
    (show Continuous (fun t : ℝ => max t 0) by fun_prop).comp_aestronglyMeasurable
      (((m i).sub mf.aestronglyMeasurable).norm.sub (ie i).aestronglyMeasurable)
  have l (i x) : ‖D i x‖ ≤ |b x| := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ D i x)]
    exact max_le (by linarith [le i x,le_abs_self (b x)]) (abs_nonneg _)
  have di (i) : Integrable (D i) μ := ib.abs.mono' (pm i) (ae_of_all _ (l i))
  have td : Tendsto (fun i => ∫ x, D i x ∂μ) atTop (𝓝 0) := by
    have a := tendsto_integral_of_dominated_convergence (μ := μ)
      (f := fun _ => (0:ℝ)) _ pm ib.abs (fun i => ae_of_all _ (l i)) (by
        filter_upwards [lim] with x hx
        refine squeeze_zero (fun i => le_max_right _ _) (fun i => max_le
          (sub_le_self _ (ne i x)) (norm_nonneg _)) ?_
        exact tendsto_iff_norm_sub_tendsto_zero.mp hx)
    simpa using a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => (∫ x, D i x ∂μ) + ∫ x, e i x ∂μ) atTop (𝓝 0) from
      by simpa using td.add t)
  have sub : Integrable (fun x => F i x - f x) μ :=
    (ib.add (ie i)).mono' ((m i).sub mf.aestronglyMeasurable) (ae_of_all _ (le i))
  have fi : Integrable (F i) μ := by
    change Integrable (F i - f) μ at sub
    simpa using sub.add mf
  rw [← integral_sub fi mf, ← integral_add (di i) (ie i)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono sub.norm ((di i).add (ie i)) ?_)
  intro x
  exact sub_le_iff_le_add.mp (le_max_left _ _)
end

section
open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
theorem power_continuous {u : ℕ → X → ℝ} {v : X → ℝ} {q A B : ℝ} (p : 0 < q)
    (b : 0 ≤ B) (F : X → ℝ → ℝ) (c : ∀ x, Continuous (F x))
    (me : ∀ w : X → ℝ, AEStronglyMeasurable w μ → AEStronglyMeasurable (fun x => F x (w x)) μ)
    (bound : ∀ x a, ‖F x a‖ ≤ A + B * |a| ^ q)
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) μ) (hv : MemLp v (ENNReal.ofReal q) μ)
    (t : Tendsto (fun i => ∫ x, |u i x - v x| ^ q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, F x (u i x) ∂μ) atTop (𝓝 (∫ x, F x (v x) ∂μ)) := by
  have ip {w : X → ℝ} (h : MemLp w (ENNReal.ofReal q) μ) :
      Integrable (fun x => |w x| ^ q) μ := by
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal p.le] using
      h.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  let e := fun i x => |u i x - v x| ^ q
  have ie (i) : Integrable (e i) μ := ip ((hu i).sub hv)
  have ep (i x) : 0 ≤ e i x := Real.rpow_nonneg (abs_nonneg _) _
  have im : TendstoInMeasure μ e atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun i => (ie i).aestronglyMeasurable) aestronglyMeasurable_zero ?_
    have l := ENNReal.tendsto_ofReal t
    rw [ENNReal.ofReal_zero] at l
    refine l.congr fun i => ?_
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (ie i)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (ep i _)]
    rfl
  let K := B * 2 ^ q
  have kp : 0 ≤ K := by unfold K; positivity
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨r,hr,l⟩ := (im.comp hs).exists_seq_tendsto_ae
  refine ⟨r,moving_bound (e := fun i x => K * e (s (r i)) x)
    (fun i => me _ (hu _).1)
    (((integrable_const A).add ((ip hv).const_mul B)).mono' (me _ hv.1)
      (ae_of_all _ fun x => bound _ _))
    ((integrable_const (A+A)).add ((ip hv).const_mul (K+B)))
    (fun i => (ie _).const_mul K) (fun i x => mul_nonneg kp (ep _ _)) ?_ ?_ ?_⟩
  · intro i x
    let a := u (s (r i)) x
    let y := v x
    have d : |a| ^ q ≤ 2 ^ q * (|y| ^ q + |a-y| ^ q) := by
      have j : |a| ≤ 2 * max |y| |a-y| := by
        linarith [abs_sub_abs_le_abs_sub a y, le_max_left |y| |a-y|,le_max_right |y| |a-y|]
      refine (Real.rpow_le_rpow (abs_nonneg _) j p.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total |y| |a-y| with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add (bound x a) (bound x y)).trans ?_)
    change _ ≤ A+A+(B * 2 ^ q + B) * |y| ^ q + B * 2 ^ q * |a-y| ^ q
    linarith [mul_le_mul_of_nonneg_left d b]
  · simp only [integral_const_mul]
    simpa only [mul_zero] using (t.comp (hs.comp hr.tendsto_atTop)).const_mul K
  · filter_upwards [l] with x hx
    apply (c x).continuousAt.tendsto.comp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    change Tendsto (fun i => |u (s (r i)) x - v x| ^ q) atTop (𝓝 0) at hx
    have h := hx.rpow_const (p := q⁻¹) (Or.inr (by positivity))
    simpa only [← Real.rpow_mul (abs_nonneg _),mul_inv_cancel₀ p.ne',Real.rpow_one,
      Real.zero_rpow (inv_ne_zero p.ne'), Real.norm_eq_abs] using h
end

section
open MeasureTheory Real

theorem entropy_tangent_bound (x : ℝ) {q T : ℝ} (p : 2 < q) (t : 0 < T) :
    (q-2)/2 * (x^2 * log (x^2)) ≤ T⁻¹ * |x| ^ q + log T * x^2 := by
  by_cases z : x = 0
  · simp [z,Real.zero_rpow (show q ≠ 0 by linarith)]
  have a := abs_pos.mpr z
  have b := Real.rpow_pos_of_pos a (q-2)
  have l := Real.log_le_sub_one_of_pos (div_pos b t)
  rw [Real.log_div b.ne' t.ne',Real.log_rpow a,Real.log_abs] at l
  have e : |x| ^ q = x^2 * |x| ^ (q-2) := by
    conv => lhs; rw [show q = 2+(q-2) by ring,Real.rpow_add a,Real.rpow_two,sq_abs]
  rw [e,Real.log_pow]
  push_cast
  rw [div_eq_mul_inv] at l
  nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg x)]

theorem entropy_growth (x : ℝ) {q : ℝ} (p : 2 < q) :
    ‖x^2 * log (x^2)‖ ≤ 1 + (2/(q-2)) * |x| ^ q := by
  have h := entropy_tangent_bound x p (T:=1) one_pos
  rw [inv_one,one_mul,Real.log_one,zero_mul,add_zero] at h
  have u : x^2 * log (x^2) ≤ 2/(q-2) * |x| ^ q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < q-2)]
    linarith
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨?_,by linarith⟩
  have hq : 0 < q-2 := by linarith
  have v : 0 ≤ 2/(q-2) * |x| ^ q := by positivity
  by_cases z : x = 0
  · simp only [z] at v ⊢
    norm_num at v ⊢
    linarith
  have a := sq_pos_of_ne_zero z
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos a) a.le
  rw [mul_sub,mul_inv_cancel₀ a.ne'] at b
  linarith
end

section
open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
theorem entropy_upper_bound {q T M : ℝ} (p : 2 < q) (t : 0 < T)
    {f : X → ℝ} (h : MemLp f 2 μ) (hq : MemLp f (ENNReal.ofReal q) μ)
    (n : (∫ x, f x ^ 2 ∂μ) = 1) (m : (∫ x, |f x| ^ q ∂μ) ≤ M*T) :
    (q-2)/2 * (∫ x, f x^2 * log (f x^2) ∂μ) ≤ M + log T := by
  have pq : 0 < q := by linarith
  have pq2 : 0 < q-2 := by linarith
  have i : Integrable (fun x => |f x| ^ q) μ := by
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal pq.le] using
      hq.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have j : Integrable (fun x => f x^2 * log (f x^2)) μ :=
    ((integrable_const (1:ℝ)).add (i.const_mul (2/(q-2)))).mono'
      (Real.continuous_mul_log.comp_aestronglyMeasurable (h.1.pow 2))
      (ae_of_all _ fun x => entropy_growth _ p)
  have l := integral_mono (j.const_mul ((q-2)/2))
    ((i.const_mul T⁻¹).add (h.integrable_sq.const_mul (log T))) (fun x => entropy_tangent_bound (f x) p t)
  simp only [Pi.add_apply] at l
  rw [integral_add (i.const_mul T⁻¹) (h.integrable_sq.const_mul (log T)),
    integral_const_mul,integral_const_mul,integral_const_mul,n,mul_one] at l
  exact l.trans (add_le_add_left (by rw [inv_mul_le_iff₀ t,mul_comm]; exact m) _)

theorem absorb_sublinear_power {q D : ℝ} (p : 2 < q) (d : 0 < D) (M : ℝ) :
    ∃ B : ℝ, ∀ E H : ℝ, 0 ≤ E →
    (q-2)/2 * H ≤ M + log ((1+E) ^ (q/2)) → D/2 * H ≤ E/2 + B := by
  let δ := (q-2)/(D*q)
  have pq : 0 < q := by linarith
  have pq2 : 0 < q-2 := by linarith
  have pd : 0 < δ := by unfold δ; positivity
  refine ⟨D/(q-2) * (M + q/2 * (δ - 1 - log δ)),?_⟩
  intro E H h l
  have e : 0 < 1+E := by linarith
  rw [log_rpow e] at l
  have r := log_le_sub_one_of_pos (mul_pos pd e)
  rw [log_mul pd.ne' e.ne'] at r
  have u : (q-2)/2 * H ≤ M + q/2 * (δ*(1+E)-1-log δ) := by
    exact l.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _)
  have w := mul_le_mul_of_nonneg_left u (show 0 ≤ D/(q-2) by positivity)
  have eq : D*q*δ = q-2 := mul_div_cancel₀ _ (by positivity)
  field_simp at w ⊢
  nlinarith [congrArg (fun x => x*E) eq]
end

section
open MeasureTheory Filter Topology

variable {d : ℕ} {q : ℝ}
theorem pot_bound (x : unitSphere d) (a : ℝ) : ‖height x ^ 2 * a ^ 2‖ ≤ a ^ 2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_height_le_one x,sq_abs (height x),abs_nonneg (height x)])

theorem perturb_continuous (k : ℝ) (p : 2 < q) {u : ℕ → unitSphere d → ℝ} {v : unitSphere d → ℝ}
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) (sigma d)) (hv : MemLp v (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |u i x - v x| ^ q ∂sigma d) atTop (𝓝 0)) :
    Tendsto (fun i => perturbation k (u i)) atTop (𝓝 (perturbation k v)) := by
  have pq : 0 < q := by linarith
  have pq2 : 0 < q-2 := by linarith
  have e := power_continuous pq (show 0 ≤ 2/(q-2) by positivity)
    (fun (_ : unitSphere d) a => a^2 * Real.log (a^2))
    (fun _ => Real.continuous_mul_log.comp (continuous_id.pow 2))
    (fun _ h => Real.continuous_mul_log.comp_aestronglyMeasurable (h.pow 2))
    (fun _ a => entropy_growth a p) hu hv t
  have w := power_continuous (A:=1) pq zero_le_one
    (fun (x : unitSphere d) a => height x ^ 2 * a^2)
    (fun _ => by fun_prop)
    (fun _ h => (show Continuous (fun x : unitSphere d => height x ^ 2) by unfold height; fun_prop).aestronglyMeasurable.mul
      (h.pow 2))
    (by
      intro x a
      refine (pot_bound x a).trans ?_
      rw [one_mul]
      rcases le_total 1 |a| with h|h
      · have j := Real.rpow_le_rpow_of_exponent_le h p.le
        rw [Real.rpow_two,sq_abs] at j
        linarith
      nlinarith [sq_abs a,abs_nonneg a,Real.rpow_nonneg (abs_nonneg a) q]) hu hv t
  exact (e.const_mul (-(d:ℝ)/2)).sub (w.const_mul (k^2/4))
end

section
open MeasureTheory Filter Topology

def sobolevMoment (d : ℕ) (q : ℝ) : Prop :=
  (∀ f G, @isWeakGradient d f G → MemLp f (ENNReal.ofReal q) (sigma d)) ∧
  ∃ M : ℝ, ∀ v ∈ admissible d,
    (∫ x, |v.1 x| ^ q ∂sigma d) ≤ M * (1 + dirichletEnergy v.2) ^ (q/2)

theorem perturb_of_moment {d : ℕ} (hd : 0 < d) (k : ℝ) {q : ℝ}
    (p : 2 < q) (sub : (d:ℝ)*(q-2) < 2*q) (h : sobolevMoment d q) :
    perturbationEstimates d k := by
  obtain ⟨mem,M,m⟩ := h
  obtain ⟨B,b⟩ := absorb_sublinear_power p (Nat.cast_pos.mpr hd) M
  refine ⟨q,1/2,B+k^2/4,p,sub,by norm_num,?_,?_⟩
  · intro v hv
    have e : 0 ≤ dirichletEnergy v.2 := integral_nonneg fun x => sq_nonneg _
    have a := b (dirichletEnergy v.2) _ e (entropy_upper_bound p (by positivity) hv.1.1
      (mem _ _ hv.1) hv.2 (m v hv))
    have zle : (∫ x, height x ^ 2 * v.1 x ^ 2 ∂sigma d) ≤ 1 := by
      refine le_trans ?_ hv.2.le
      exact integral_mono_of_nonneg (ae_of_all _ fun x => by dsimp; positivity)
        hv.1.1.integrable_sq (ae_of_all _ fun x => (le_abs_self _).trans (pot_bound x _))
    unfold functional perturbation
    linarith [mul_le_mul_of_nonneg_left zle (sq_nonneg k)]
  · intro u v C hu hv t
    exact perturb_continuous k p (u := fun i => (u i).1)
      (fun i => mem _ _ (hu i).1.1) (mem _ _ hv) t

theorem subcritical_choice (d : ℕ) :
    2 < 2 + 1/((d:ℝ)+1) ∧ (d:ℝ)*((2 + 1/((d:ℝ)+1))-2) < 2*(2 + 1/((d:ℝ)+1)) := by
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  field_simp
  nlinarith
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

theorem weak_limit_filter {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (x : ℕ → V) (C : ℝ) (b : ∀ i, ‖x i‖ ^ 2 ≤ C) :
    ∃ y : V, ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      (∀ a, Tendsto (fun i => ⟪x i,a⟫) l (𝓝 ⟪y,a⟫)) ∧
      ∀ L, Tendsto (fun i => ‖x i‖ ^ 2) atTop (𝓝 L) → ‖y‖ ^ 2 ≤ L := by
  let f := fun i => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (x i))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨z,_,t⟩ := (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ V) (Real.sqrt C)).ultrafilter_le_nhds
    (u.map f) (by
      rw [le_principal_iff]
      change ∀ᶠ i in (u : Filter ℕ), WeakDual.toStrongDual (f i) ∈ Metric.closedBall (0 : StrongDual ℝ V) (Real.sqrt C)
      apply Filter.Eventually.of_forall
      intro i
      change InnerProductSpace.toDual ℝ V (x i) ∈ Metric.closedBall (0 : StrongDual ℝ V) _
      rw [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
      exact Real.le_sqrt_of_sq_le (b i))
  let y := (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual z)
  have h (a : V) : Tendsto (fun i => ⟪x i,a⟫) (u : Filter ℕ) (𝓝 ⟪y,a⟫) := by
    unfold y
    rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous a).tendsto z).comp (show Tendsto f (u : Filter ℕ) (𝓝 z) from t)
  refine ⟨y,u,inferInstance,Ultrafilter.of_le _,h,fun L l => ?_⟩
  have j := (h y).const_mul 2
  rw [real_inner_self_eq_norm_sq] at j
  have a := le_of_tendsto_of_tendsto j (((l.mono_left (Ultrafilter.of_le _))).add_const (‖y‖^2))
    (Eventually.of_forall fun i => by
      have n := sq_nonneg ‖x i - y‖
      rw [norm_sub_sq_real] at n
      linarith)
  linarith
end

section
open MeasureTheory Filter Topology Set

variable {d : ℕ} {q : ℝ} {u : ℕ → unitSphere d → ℝ} {f : unitSphere d → ℝ}
theorem scalar_tests (p : 2 < q)
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) (sigma d)) (hf : MemLp f (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |u i x - f x| ^ q ∂sigma d) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, u i x ^ 2 ∂sigma d) atTop (𝓝 (∫ x, f x ^ 2 ∂sigma d)) ∧
    ∀ w : unitSphere d → ℝ, Continuous w →
      Tendsto (fun i => ∫ x, u i x * w x ∂sigma d) atTop (𝓝 (∫ x, f x * w x ∂sigma d)) := by
  have pq : 0 < q := by linarith
  have a (v : ℝ) : v^2 ≤ 1 + |v| ^ q := by
    rcases le_total 1 |v| with h|h
    · have j := Real.rpow_le_rpow_of_exponent_le h p.le
      rw [Real.rpow_two,sq_abs] at j
      linarith
    nlinarith [sq_abs v,abs_nonneg v,Real.rpow_nonneg (abs_nonneg v) q]
  constructor
  · exact power_continuous (A:=1) pq zero_le_one (fun _ v => v^2)
      (fun _ => by fun_prop) (fun _ m => m.pow 2)
      (fun _ v => by simpa [abs_of_nonneg (sq_nonneg v)] using a v) hu hf t
  intro w hw
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine power_continuous (A:=1+C^2) pq zero_le_one (fun x v => v * w x)
    (fun _ => by fun_prop) (fun _ m => m.mul hw.aestronglyMeasurable) ?_ hu hf t
  intro x v
  rw [norm_mul,Real.norm_eq_abs,one_mul]
  nlinarith [a v,c x (mem_univ _),sq_abs v,sq_nonneg (|v|-C),
    mul_le_mul_of_nonneg_left (c x (mem_univ _)) (abs_nonneg v)]
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma pair_integral {G A : unitSphere d → ambientSpace d} (h : MemLp G 2 (sigma d)) (a : MemLp A 2 (sigma d)) :
    ⟪h.toLp G,a.toLp A⟫ = ∫ x, ⟪G x,A x⟫ ∂sigma d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,a.coeFn_toLp] with x hx ax
  rw [hx,ax]

lemma field_energy {G : unitSphere d → ambientSpace d} (h : MemLp G 2 (sigma d)) :
    ‖h.toLp G‖^2 = dirichletEnergy G := by
  rw [← real_inner_self_eq_norm_sq,pair_integral]
  simp only [dirichletEnergy,real_inner_self_eq_norm_sq]

theorem field_limit (G : ℕ → unitSphere d → ambientSpace d) (C : ℝ)
    (h : ∀ i, MemLp (G i) 2 (sigma d)) (b : ∀ i, dirichletEnergy (G i) ≤ C)
    (tan : ∀ i, ∀ᵐ x ∂sigma d, ⟪G i x,x.val⟫ = 0) :
    ∃ V : unitSphere d → ambientSpace d, MemLp V 2 (sigma d) ∧ (∀ᵐ x ∂sigma d, ⟪V x,x.val⟫ = 0) ∧
    (∀ L, Tendsto (fun i => dirichletEnergy (G i)) atTop (𝓝 L) → dirichletEnergy V ≤ L) ∧
    ∀ A : unitSphere d → ambientSpace d, MemLp A 2 (sigma d) → ∀ r,
      Tendsto (fun i => ∫ x, ⟪G i x,A x⟫ ∂sigma d) atTop (𝓝 r) →
      (∫ x, ⟪V x,A x⟫ ∂sigma d) = r := by
  obtain ⟨V,l,hl,le,w,e⟩ := weak_limit_filter (fun i => (h i).toLp (G i)) C
    (by intro i; rw [field_energy]; exact b i)
  have a := Lp.memLp V
  have test (A : unitSphere d → ambientSpace d) (m : MemLp A 2 (sigma d)) (r : ℝ)
      (t : Tendsto (fun i => ∫ x, ⟪G i x,A x⟫ ∂sigma d) atTop (𝓝 r)) :
      (∫ x, ⟪V x,A x⟫ ∂sigma d) = r := by
    have j := w (m.toLp A)
    simp_rw [pair_integral (h _) m] at j
    rw [← pair_integral a m, Lp.toLp_coeFn]
    exact tendsto_nhds_unique j (t.mono_left le)
  refine ⟨V,a,?_,?_,test⟩
  · let r := fun x : unitSphere d => ⟪V x,x.val⟫
    have mr : MemLp r 2 (sigma d) := a.mono
      (a.1.inner continuous_subtype_val.aestronglyMeasurable) (ae_of_all _ fun x => by
        simpa [r] using norm_inner_le_norm (𝕜 := ℝ) (V x) x.val)
    have m : MemLp (fun x : unitSphere d => r x • x.val) 2 (sigma d) := mr.mono
      (mr.1.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp [norm_smul])
    have z := test _ m 0 (by
      refine tendsto_const_nhds.congr (fun i => ?_)
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [tan i] with x hx
      simp [real_inner_smul_right,hx])
    simp only [real_inner_smul_right,← show ∀ x, r x = ⟪V x,x.val⟫ from fun _ => rfl,← sq] at z
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      mr.integrable_sq).mp z] with x hx
    exact sq_eq_zero_iff.mp hx
  · intro L t
    rw [← field_energy a,Lp.toLp_coeFn]
    apply e
    simpa only [field_energy] using t
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {q : ℝ}

theorem close_graph (p : 2 < q) (u : ℕ → SobolevPair d) (C : ℝ)
    (b : ∀ i, u i ∈ admissible d ∧ dirichletEnergy (u i).2 ≤ C)
    (hu : ∀ i, MemLp (u i).1 (ENNReal.ofReal q) (sigma d))
    (f : unitSphere d → ℝ) (hf : MemLp f (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |(u i).1 x - f x| ^ q ∂sigma d) atTop (𝓝 0)) :
    ∃ V, (f,V) ∈ admissible d ∧
      ∀ L, Tendsto (fun i => dirichletEnergy (u i).2) atTop (𝓝 L) → dirichletEnergy V ≤ L := by
  obtain ⟨V,m,tan,e,w⟩ := field_limit (fun i => (u i).2) C
    (fun i => (b i).1.1.2.1) (fun i => (b i).2) (fun i => (b i).1.1.2.2.1)
  obtain ⟨n,l⟩ := scalar_tests p (u := fun i => (u i).1) hu hf t
  have pq : (2 : ENNReal) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal p.le
  refine ⟨V,⟨⟨hf.mono_exponent pq,m,tan,?_⟩,tendsto_nhds_unique n
    (tendsto_const_nhds.congr fun i => (b i).1.2.symm)⟩,e⟩
  intro a φ h
  have cg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (ambientSpace d)).symm.continuous.comp (h.continuous_fderiv (by simp))
  have g : Continuous (tangentGradient φ) := by unfold tangentGradient; fun_prop
  have cp := h.continuous
  have ca : Continuous (fun x : unitSphere d => φ x.val • a) := by fun_prop
  have j := w _ (ca.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (∫ x, f x * (d * φ x.val * ⟪x.val,a⟫ - ⟪tangentGradient φ x,a⟫) ∂sigma d) (by
      simp only [real_inner_smul_right]
      exact (l _ (by fun_prop)).congr (fun i => ((b i).1.1.2.2.2 a φ h).symm))
  simpa only [real_inner_smul_right] using j
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {q : ℝ}
def scalarCompact (d : ℕ) (q : ℝ) : Prop :=
  ∀ (u : ℕ → SobolevPair d) (C : ℝ),
    (∀ i, isWeakGradient (u i).1 (u i).2 ∧ (∫ x, (u i).1 x ^ 2 ∂sigma d) + dirichletEnergy (u i).2 ≤ C) →
    ∃ f : unitSphere d → ℝ, MemLp f (ENNReal.ofReal q) (sigma d) ∧
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ i, MemLp (u (s i)).1 (ENNReal.ofReal q) (sigma d)) ∧
      Tendsto (fun i => ∫ x, |(u (s i)).1 x - f x| ^ q ∂sigma d) atTop (𝓝 0)

theorem rellich_of_scalar
    (c : ∀ q : ℝ, 2 < q → (d:ℝ)*(q-2) < 2*q → scalarCompact d q) : rellich d := by
  intro q p r u C h
  obtain ⟨f,m,s,hs,hu,t⟩ := c q p r u (1+C) (fun i =>
    ⟨(h i).1.1,by rw [(h i).1.2]; exact add_le_add_right (h i).2 _⟩)
  obtain ⟨V,b,e⟩ := close_graph p (fun i => u (s i)) C (fun i => h _) hu f m t
  exact ⟨(f,V),b,s,hs,t,e⟩

theorem unit_bound (p : 2 < q) (c : scalarCompact d q) :
    ∃ M : ℝ, ∀ v : SobolevPair d, isWeakGradient v.1 v.2 →
      (∫ x, v.1 x ^ 2 ∂sigma d) + dirichletEnergy v.2 ≤ 1 → (∫ x, |v.1 x| ^ q ∂sigma d) ≤ M := by
  by_contra! h
  choose u hu bu big using fun i : ℕ => h i
  obtain ⟨f,m,s,hs,hm,t⟩ := c u 1 (fun i => ⟨hu i,bu i⟩)
  have pq : 0 < q := by linarith
  have v := power_continuous (A:=0) pq zero_le_one
    (fun (_ : unitSphere d) a => |a| ^ q)
    (fun _ => continuous_abs.rpow_const (fun _ => Or.inr pq.le))
    (fun _ a => (continuous_abs.rpow_const (fun _ => Or.inr pq.le)).comp_aestronglyMeasurable a)
    (fun _ a => by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      zero_add,one_mul]) (u := fun i => (u (s i)).1) hm m t
  exact not_tendsto_atTop_of_tendsto_nhds v (tendsto_atTop_mono
    (fun i => (big (s i)).le) (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop))
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {q : ℝ}
theorem moment_of_scalar (p : 2 < q) (c : scalarCompact d q) : sobolevMoment d q := by
  constructor
  · intro f G h
    obtain ⟨_,_,_,_,m,_⟩ := c (fun _ => (f,G)) _ (fun _ => ⟨h,le_rfl⟩)
    exact m 0
  obtain ⟨M,m⟩ := unit_bound p c
  refine ⟨M,fun v hv => ?_⟩
  let T := 1 + dirichletEnergy v.2
  have enp : 0 ≤ dirichletEnergy v.2 := integral_nonneg fun _ => sq_nonneg _
  have tp : 0 < T := by unfold T; positivity
  let a := (Real.sqrt T)⁻¹
  have ap : 0 < a := by unfold a; positivity
  have h := m ((fun x => a*v.1 x),(fun x => a • v.2 x)) (hv.1.scale a) (by
    simp only [dirichletEnergy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
    rw [hv.2,← mul_add]
    change a^2 * T ≤ 1
    rw [show a = _ from rfl,inv_pow,Real.sq_sqrt tp.le,inv_mul_cancel₀ tp.ne'])
  simp only [abs_mul,abs_of_pos ap,Real.mul_rpow ap.le (abs_nonneg _),integral_const_mul] at h
  have eq : a ^ q = (T ^ (q/2))⁻¹ := by
    unfold a
    rw [Real.inv_rpow (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul tp.le]
    ring_nf
  rw [eq,inv_mul_le_iff₀ (by positivity),mul_comm] at h
  exact h

theorem perturb_of_scalar (hd : 0 < d) (k : ℝ)
    (c : scalarCompact d (2+1/((d:ℝ)+1))) : perturbationEstimates d k :=
  perturb_of_moment hd k (subcritical_choice d).1 (subcritical_choice d).2
    (moment_of_scalar (subcritical_choice d).1 c)
end

section
open MeasureTheory Set Filter Topology BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X}

theorem kernel_compact (f : ℕ → X → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (M : ℝ) (p : 0 < M) (b : ∀ i, (∫ y, ‖f i y‖ ∂μ) ≤ M)
    (K : X × X → ℝ) (c : Continuous K) :
    ∃ F : ℕ → BoundedContinuousFunction X ℝ, IsCompact (closure (range F)) ∧
      ∀ i x, F i x = ∫ y, K (x,y) * f i y ∂μ := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have est (i) (g : X → ℝ) (cg : Continuous g) (A : ℝ) (a : 0 ≤ A) (l : ∀ y, ‖g y‖ ≤ A) :
      Integrable (fun y => g y * f i y) μ ∧ ‖∫ y, g y * f i y ∂μ‖ ≤ A*M := by
    have j := (hf i).norm.const_mul A
    have v (y) : ‖g y * f i y‖ ≤ A * ‖f i y‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (l y) (norm_nonneg _)
    have u := j.mono' (cg.aestronglyMeasurable.mul (hf i).1) (ae_of_all _ v)
    refine ⟨u,(norm_integral_le_integral_norm _).trans ((integral_mono u.norm j v).trans ?_)⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (b i) a
  let T := fun i x => ∫ y, K (x,y) * f i y ∂μ
  have j (i x) := est i (fun y => K (x,y)) (by fun_prop) |B| (abs_nonneg _)
    (fun y => (hB _ (mem_univ _)).trans (le_abs_self _))
  have eq : Equicontinuous T := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε e
    obtain ⟨δ,d,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous c) (ε/2/M) (by positivity)
    refine ⟨δ,d,fun z hz i => ?_⟩
    rw [dist_eq_norm]
    unfold T
    rw [← integral_sub (j i x).1 (j i z).1]
    simp_rw [← sub_mul]
    refine (est i (fun y => K (x,y)-K (z,y)) (by fun_prop)
      (ε/2/M) (by positivity) (fun y => ?_)).2.trans_lt ?_
    · rw [← dist_eq_norm]
      exact (h (by simpa [Prod.dist_eq,dist_comm] using hz)).le
    rw [div_mul_cancel₀ _ p.ne']
    linarith
  let F := fun i => mkOfCompact (⟨T i,eq.continuous i⟩ : C(X,ℝ))
  refine ⟨F,arzela_ascoli (Icc (-(|B| * M)) (|B| * M)) isCompact_Icc _ ?_ ?_,fun _ _ => rfl⟩
  · rintro _ x ⟨i,rfl⟩
    exact abs_le.mp (j i x).2
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε e
  obtain ⟨δ,d,h⟩ := Metric.equicontinuousAt_iff.mp (eq x) ε e
  refine ⟨δ,d,fun y hy i => ?_⟩
  rcases i with ⟨_,i,rfl⟩
  exact h y hy i
end

section
open MeasureTheory Set Topology Filter BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
theorem approx_compact {q : ℝ} (pq : 1 ≤ q)
    (u : ℕ → X → ℝ) (me : ∀ i, AEStronglyMeasurable (u i) μ)
    (a : ∀ ε : ℝ, 0 < ε → ∃ F : ℕ → BoundedContinuousFunction X ℝ,
      IsCompact (closure (range F)) ∧ ∀ i, eLpNorm (u i - ⇑(F i)) (ENNReal.ofReal q) μ < ENNReal.ofReal ε) :
    ∃ f : X → ℝ, MemLp f (ENNReal.ofReal q) μ ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ i, MemLp (u (s i)) (ENNReal.ofReal q) μ) ∧
      Tendsto (fun i => ∫ x, |u (s i) x - f x| ^ q ∂μ) atTop (𝓝 0) := by
  let p := ENNReal.ofReal q
  have qp : 0 < q := by linarith
  haveI : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal pq⟩
  have h (i) : MemLp (u i) p μ := by
    obtain ⟨F,_,l⟩ := a 1 one_pos
    have m : MemLp (F i) p μ := (F i).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have j : MemLp (u i - ⇑(F i)) p μ :=
      ⟨(me i).sub m.1,(l i).trans_le le_top⟩
    simpa using j.add m
  let U := fun i => (h i).toLp (u i)
  have tb : TotallyBounded (range U) := by
    rw [Metric.totallyBounded_iff]
    intro ε e
    obtain ⟨F,c,l⟩ := a (ε/2) (by positivity)
    let L := (toLp p μ ℝ : BoundedContinuousFunction X ℝ →L[ℝ] Lp ℝ p μ)
    obtain ⟨t,ft,b⟩ := Metric.totallyBounded_iff.mp
      (c.image L.continuous).totallyBounded (ε/2) (by positivity)
    refine ⟨t,ft,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy,r⟩ := mem_iUnion₂.mp (b (mem_image_of_mem L (subset_closure (mem_range_self i))))
    refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
    rw [Metric.mem_ball] at r ⊢
    have d : dist (U i) (L (F i)) < ε/2 := by
      rw [Lp.dist_def,eLpNorm_congr_ae ((h i).coeFn_toLp.sub (coeFn_toLp p μ ℝ (F i)))]
      exact ENNReal.toReal_lt_of_lt_ofReal (l i)
    linarith [dist_triangle (U i) (L (F i)) y]
  obtain ⟨v,_,s,hs,t⟩ := (isCompact_iff_totallyBounded_isComplete.mpr
    ⟨tb.closure,isClosed_closure.isComplete⟩).tendsto_subseq
      (x:=U) (fun i => subset_closure (mem_range_self i))
  refine ⟨v,Lp.memLp v,s,hs,fun i => h _,?_⟩
  have j := (tendsto_iff_dist_tendsto_zero.mp t).rpow_const (p:=q) (Or.inr qp.le)
  rw [Real.zero_rpow qp.ne'] at j
  refine j.congr fun i => ?_
  rw [Function.comp_apply,Lp.dist_def,eLpNorm_congr_ae
    ((h (s i)).coeFn_toLp.sub (EventuallyEq.rfl : (⇑v) =ᵐ[μ] ⇑v)),
    ((h (s i)).sub (Lp.memLp v)).eLpNorm_eq_integral_rpow_norm (by positivity)
      ENNReal.ofReal_ne_top]
  simp only [p,ENNReal.toReal_ofReal qp.le,Pi.sub_apply,Real.norm_eq_abs]
  have nn : 0 ≤ ∫ x, |u (s i) x - v x| ^ q ∂μ := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (by positivity),← Real.rpow_mul nn,inv_mul_cancel₀ qp.ne',Real.rpow_one]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}
def zonalPower (a : unitSphere d) (n : ℕ) (y : ambientSpace d) := (1 + ⟪a.val,y⟫)^n
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {q : ℝ}

def zonalTail (d : ℕ) (q : ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ r : ℝ, ∀ f G, @isWeakGradient d f G →
    (∫ x, f x ^ 2 ∂sigma d) + dirichletEnergy G ≤ C →
    eLpNorm (f - fun x : unitSphere d => ∫ y : unitSphere d, r * zonalPower x n y.val * f y ∂sigma d)
      (ENNReal.ofReal q) (sigma d) < ENNReal.ofReal ε

theorem scalar_of_tail (p : 2 < q) (a : zonalTail d q) : scalarCompact d q := by
  intro u C h
  have m (i) := (h i).1.1
  have j (i) := (m i).integrable (by norm_num)
  have l (i) : (∫ x, ‖(u i).1 x‖ ∂sigma d) ≤ 1 + |C| := by
    have e : 0 ≤ dirichletEnergy (u i).2 := integral_nonneg fun _ => sq_nonneg _
    have b := integral_mono (j i).norm ((integrable_const (1:ℝ)).add (m i).integrable_sq)
      (fun x => by
        simp only [Pi.add_apply,Real.norm_eq_abs]
        nlinarith [sq_abs ((u i).1 x),sq_nonneg (|(u i).1 x| - 1)])
    simp only [Pi.add_apply] at b
    rw [integral_add (integrable_const _) (m i).integrable_sq,integral_const] at b
    simp at b
    simp only [Real.norm_eq_abs]
    linarith [(h i).2,le_abs_self C]
  refine approx_compact (by linarith : 1 ≤ q) (fun i => (u i).1) (fun i => (m i).1) ?_
  intro ε e
  obtain ⟨n,r,b⟩ := a C ε e
  obtain ⟨F,c,t⟩ := kernel_compact (fun i => (u i).1) j _ (by positivity : 0 < 1 + |C|) l
    (fun z : unitSphere d × unitSphere d => r * zonalPower z.1 n z.2.val)
    (by unfold zonalPower; fun_prop)
  refine ⟨F,c,fun i => ?_⟩
  rw [funext (t i)]
  exact b _ _ (h i).1 (h i).2

theorem both_of_tail (hd : 0 < d) (k : ℝ)
    (a : ∀ q : ℝ, 2 < q → (d:ℝ)*(q-2) < 2*q → zonalTail d q) :
    rellich d ∧ perturbationEstimates d k :=
  ⟨rellich_of_scalar (fun q p r => scalar_of_tail p (a q p r)),
    perturb_of_scalar hd k (scalar_of_tail (subcritical_choice d).1
      (a _ (subcritical_choice d).1 (subcritical_choice d).2))⟩
end

end TiltedSphere
