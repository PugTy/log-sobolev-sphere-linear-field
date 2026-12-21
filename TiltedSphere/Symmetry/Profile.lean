import TiltedSphere.Basic.Sphere

/-! Bound the derivative of the logarithmic profile on the closed interval. Compare opposite heights to force an affine profile with slope κ or −κ. -/

noncomputable section
namespace TiltedSphere

section
open Set MeasureTheory
open scoped ContDiff

structure SlopeProfile (d κ : ℝ) (p p1 p2 u : ℝ → ℝ) : Prop where
  cp : ContinuousOn p (Icc (-1) 1)
  cp1 : ContinuousOn p1 (Icc (-1) 1)
  cu : ContinuousOn u (Icc (-1) 1)
  hp : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt p (p1 z) z
  hp1 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt p1 (p2 z) z
  hu : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (p z) z
  ode : ∀ z ∈ Ioo (-1 : ℝ) 1,
    (1 - z ^ 2) * p2 z + ((1 - z ^ 2) * p z - (d + 2) * z) * p1 z = z * (p z ^ 2 - κ ^ 2)

variable {d κ : ℝ} {p p1 p2 u : ℝ → ℝ}

lemma neg_mem_icc {z : ℝ} (h : z ∈ Icc (-1 : ℝ) 1) : -z ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

lemma neg_mem_ioo {z : ℝ} (h : z ∈ Ioo (-1 : ℝ) 1) : -z ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

lemma SlopeProfile.reflect (h : SlopeProfile d κ p p1 p2 u) :
    SlopeProfile d κ (fun z => -p (-z)) (fun z => p1 (-z)) (fun z => -p2 (-z)) (fun z => u (-z)) := by
  have cn : ContinuousOn (fun z : ℝ => -z) (Icc (-1) 1) := continuousOn_neg
  have mt : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) := fun z hz => neg_mem_icc hz
  refine ⟨(h.cp.comp cn mt).neg, h.cp1.comp cn mt, h.cu.comp cn mt, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have := ((h.hp _ (neg_mem_ioo hz)).comp z (hasDerivAt_neg z)).neg
    exact this.congr_deriv (by ring)
  · intro z hz
    have := (h.hp1 _ (neg_mem_ioo hz)).comp z (hasDerivAt_neg z)
    exact this.congr_deriv (by ring)
  · intro z hz
    have := (h.hu _ (neg_mem_ioo hz)).comp z (hasDerivAt_neg z)
    exact this.congr_deriv (by ring)
  · intro z hz
    have := h.ode _ (neg_mem_ioo hz)
    linear_combination (-1 : ℝ) * this

lemma one_sub_sq_pos {z : ℝ} (h : z ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - z ^ 2 := by nlinarith [h.1, h.2]

lemma has_deriv_at_weight (r : ℝ) {z : ℝ} (h : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z : ℝ => (1 - z ^ 2) ^ r) (-(2 * r * z) * (1 - z ^ 2) ^ (r - 1)) z := by
  have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  exact (h1.rpow_const (p := r) (Or.inl (one_sub_sq_pos h).ne')).congr_deriv (by ring)

lemma weight_rpow_succ (r : ℝ) {z : ℝ} (h : z ∈ Ioo (-1 : ℝ) 1) :
    (1 - z ^ 2) ^ r = (1 - z ^ 2) * (1 - z ^ 2) ^ (r - 1) := by
  conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add_one (one_sub_sq_pos h).ne']
  ring

lemma continuous_weight {r : ℝ} (hr : 0 ≤ r) : Continuous (fun z : ℝ => (1 - z ^ 2) ^ r) :=
  (by fun_prop : Continuous fun z : ℝ => 1 - z ^ 2).rpow_const fun _ => Or.inr hr

lemma weight_at_endpoint {r z : ℝ} (hr : 0 < r) (hz : z ^ 2 = 1) : (1 - z ^ 2) ^ r = 0 := by
  rw [hz, sub_self, Real.zero_rpow hr.ne']

lemma comp_left {f : ℝ → ℝ} {l k z0 : ℝ} (hl : l < z0) (hf : ContinuousOn f (Icc l z0))
    (h : k < f z0) : ∃ a ∈ Ico l z0, (a = l ∨ f a = k) ∧ ∀ x ∈ Ioc a z0, k < f x := by
  by_cases hne : (Icc l z0 ∩ f ⁻¹' Iic k).Nonempty
  · have hc : IsCompact (Icc l z0 ∩ f ⁻¹' Iic k) :=
      isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨a, ⟨ha, hak⟩, hmax⟩ := hc.exists_isGreatest hne
    have hak' : f a ≤ k := hak
    have haz : a < z0 := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
    have hgt : ∀ x ∈ Ioc a z0, k < f x := by
      intro x hx
      by_contra hcon
      have : x ≤ a := hmax ⟨⟨ha.1.trans hx.1.le, hx.2⟩, not_lt.mp hcon⟩
      linarith [hx.1]
    refine ⟨a, ⟨ha.1, haz⟩, Or.inr ?_, hgt⟩
    by_contra hcon
    have hlt : f a < k := lt_of_le_of_ne hak' hcon
    obtain ⟨x, hx, hxk⟩ := intermediate_value_Icc haz.le
      (hf.mono (Icc_subset_Icc_left ha.1)) ⟨hak', h.le⟩
    have hxa : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hcon hxk)
    linarith [hgt x ⟨hxa, hx.2⟩]
  · refine ⟨l, ⟨le_rfl, hl⟩, Or.inl rfl, fun x hx => ?_⟩
    by_contra hcon
    exact hne ⟨x, ⟨hx.1.le, hx.2⟩, not_lt.mp hcon⟩

lemma comp_both {f : ℝ → ℝ} {k z0 : ℝ} (hz : z0 ∈ Ioo (-1 : ℝ) 1)
    (hf : ContinuousOn f (Icc (-1) 1)) (h : k < f z0) :
    ∃ a ∈ Ico (-1 : ℝ) z0, ∃ b ∈ Ioc z0 (1 : ℝ), (a = -1 ∨ f a = k) ∧ (b = 1 ∨ f b = k) ∧
      ∀ x ∈ Ioo a b, k < f x := by
  obtain ⟨a, ha, ha', hagt⟩ := comp_left hz.1 (hf.mono (Icc_subset_Icc_right hz.2.le)) h
  have hg : ContinuousOn (fun x => f (-x)) (Icc (-1) (-z0)) :=
    hf.comp continuousOn_neg fun x hx => ⟨by linarith [hx.2, hz.1], by linarith [hx.1]⟩
  obtain ⟨b, hb, hb', hbgt⟩ := comp_left (f := fun x => f (-x)) (k := k) (z0 := -z0)
    (by linarith [hz.2]) hg (by simpa using h)
  refine ⟨a, ha, -b, ⟨by linarith [hb.2], by linarith [hb.1]⟩, ha', ?_, fun x hx => ?_⟩
  · rcases hb' with hb' | hb'
    · left; rw [hb']; norm_num
    · right; exact hb'
  · rcases le_or_gt x z0 with hxz | hxz
    · exact hagt x ⟨hx.1, hxz⟩
    · simpa using hbgt (-x) ⟨by linarith [hx.2], by linarith⟩

lemma has_deriv_at_prim (hd : 0 < d) (h : SlopeProfile d κ p p1 p2 u) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => (1 - z ^ 2) ^ (d / 2 + 1) * Real.exp (u z) *
        ((p z ^ 2 - κ ^ 2) * p1 z + (p z ^ 2 - κ ^ 2) ^ 2 * (1 / (d + 2))))
      ((1 - z ^ 2) ^ (d / 2 + 1) * Real.exp (u z) * (p z * (2 * p1 z ^ 2 +
        (4 * (p z ^ 2 - κ ^ 2) * p1 z + (p z ^ 2 - κ ^ 2) ^ 2) * (1 / (d + 2))))) z := by
  have hc : 1 / (d + 2) * (d + 2) = 1 := by field_simp
  have hG : HasDerivAt (fun z => p z ^ 2 - κ ^ 2) (2 * p z * p1 z) z := by
    simpa using ((h.hp z hz).pow 2).sub_const (κ ^ 2)
  have hm := (has_deriv_at_weight (d / 2 + 1) hz).mul (h.hu z hz).exp
  have := hm.mul ((hG.mul (h.hp1 z hz)).add ((hG.pow 2).mul_const (1 / (d + 2))))
  refine this.congr_deriv ?_
  have hs := weight_rpow_succ (d / 2 + 1) hz
  have ho := h.ode z hz
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  rw [hs]
  generalize (1 - z ^ 2) ^ (d / 2 + 1 - 1) = X
  generalize 1 / (d + 2) = c at *
  generalize Real.exp (u z) = e
  push_cast
  linear_combination (X * e * (p z ^ 2 - κ ^ 2)) * ho
    - (z * X * e * (p z ^ 2 - κ ^ 2) ^ 2) * hc

lemma le_kappa (hd : 0 < d) (hκ : 0 ≤ κ) (h : SlopeProfile d κ p p1 p2 u) :
    ∀ z ∈ Icc (-1 : ℝ) 1, p z ≤ κ := by
  have hin : ∀ z ∈ Ioo (-1 : ℝ) 1, p z ≤ κ := by
    intro z0 hz0
    by_contra hcon
    obtain ⟨a, ha, b, hb, ha', hb', hgt⟩ := comp_both hz0 h.cp (not_le.mp hcon)
    set Φ : ℝ → ℝ := fun z => (1 - z ^ 2) ^ (d / 2 + 1) * Real.exp (u z) *
        ((p z ^ 2 - κ ^ 2) * p1 z + (p z ^ 2 - κ ^ 2) ^ 2 * (1 / (d + 2))) with hΦ
    have hab : a < b := ha.2.trans hb.1
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    have hsubo : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha.1 hb.2
    have hcont : ContinuousOn Φ (Icc a b) := by
      have := h.cp.mono hsub
      have := h.cp1.mono hsub
      have := h.cu.mono hsub
      have := (continuous_weight (r := d / 2 + 1) (by positivity)).continuousOn (s := Icc a b)
      rw [hΦ]
      fun_prop
    have hmono : StrictMonoOn Φ (Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(has_deriv_at_prim hd h (hsubo hx)).deriv]
      have hpk := hgt x hx
      have hG : 0 < p x ^ 2 - κ ^ 2 := by nlinarith
      have hm : 0 < (1 - x ^ 2) ^ (d / 2 + 1) := Real.rpow_pos_of_pos (one_sub_sq_pos (hsubo hx)) _
      have hc0 : 0 < 1 / (d + 2) := by positivity
      have hc1 : 1 / (d + 2) < 1 / 2 := by
        apply one_div_lt_one_div_of_lt <;> linarith
      generalize 1 / (d + 2) = c at hc0 hc1
      generalize p x ^ 2 - κ ^ 2 = G at hG
      have hbr : 0 < 2 * p1 x ^ 2 + (4 * G * p1 x + G ^ 2) * c := by
        have e1 : 2 * p1 x ^ 2 + (4 * G * p1 x + G ^ 2) * c
            = 2 * (p1 x + c * G) ^ 2 + c * G ^ 2 * (1 - 2 * c) := by ring
        have : 0 < c * G ^ 2 * (1 - 2 * c) := by
          have : 0 < 1 - 2 * c := by linarith
          positivity
        rw [e1]; positivity
      have hp0 : 0 < p x := by linarith
      positivity
    have hzero : ∀ x, (x ^ 2 = 1 ∨ p x = κ) → Φ x = 0 := by
      rintro x (hx | hx)
      · simp only [hΦ]; rw [weight_at_endpoint (by positivity) hx]; ring
      · simp only [hΦ]; rw [hx]; ring
    have h1 : Φ a = 0 := hzero a (ha'.imp (by rintro rfl; norm_num) id)
    have h2 : Φ b = 0 := hzero b (hb'.imp (by rintro rfl; norm_num) id)
    have := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    linarith
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  intro z hz
  exact le_on_closure hin (by rw [hcl]; exact h.cp) continuousOn_const (by rw [hcl]; exact hz)

lemma abs_le_kappa (hd : 0 < d) (hκ : 0 ≤ κ) (h : SlopeProfile d κ p p1 p2 u) :
    ∀ z ∈ Icc (-1 : ℝ) 1, |p z| ≤ κ := by
  intro z hz
  have h1 := le_kappa hd hκ h z hz
  have h2 := le_kappa hd hκ h.reflect (-z) (neg_mem_icc hz)
  simp only [neg_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma const_right (h : SlopeProfile d κ p p1 p2 u) {c z0 z1 : ℝ} (hc : c ^ 2 = κ ^ 2)
    (h0 : z0 ∈ Ioo (-1 : ℝ) 1) (h1 : z1 ∈ Ioo (-1 : ℝ) 1) (h01 : z0 ≤ z1)
    (hpc : p z0 = c) (hp0 : p1 z0 = 0) : p z1 = c := by
  have hsub : Icc z0 z1 ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨h0.1.trans_le hx.1, hx.2.trans_lt h1.2⟩
  have hsub' : Icc z0 z1 ⊆ Icc (-1 : ℝ) 1 := hsub.trans Ioo_subset_Icc_self
  have cp := h.cp.mono hsub'
  have cp1 := h.cp1.mono hsub'
  have hW : ∀ x ∈ Icc z0 z1, (1 - x ^ 2) ≠ 0 := fun x hx => (one_sub_sq_pos (hsub hx)).ne'
  have cα : ContinuousOn (fun x => x * (p x + c) / (1 - x ^ 2)) (Icc z0 z1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hW
  have cβ : ContinuousOn (fun x => -((1 - x ^ 2) * p x - (d + 2) * x) / (1 - x ^ 2))
      (Icc z0 z1) := ContinuousOn.div (by fun_prop) (by fun_prop) hW
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cα
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cβ
  set K : ℝ := 1 + A + 2 * B with hK
  set F : ℝ → ℝ := fun x => ((p x - c) ^ 2 + p1 x ^ 2) * Real.exp (-K * x) with hF
  have hder : ∀ x ∈ Icc z0 z1, HasDerivAt F
      ((2 * (p x - c) * p1 x + 2 * p1 x * p2 x) * Real.exp (-K * x)
        + ((p x - c) ^ 2 + p1 x ^ 2) * (Real.exp (-K * x) * -K)) x := by
    intro x hx
    have e1 := (((h.hp x (hsub hx)).sub_const c).pow 2).add ((h.hp1 x (hsub hx)).pow 2)
    have e2 : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * x) * -K) x := by
      simpa using ((hasDerivAt_id x).const_mul (-K)).exp
    refine (e1.mul e2).congr_deriv ?_
    simp
  have hanti : AntitoneOn F (Icc z0 z1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => ((hder x (interior_subset hx)).differentiableAt).differentiableWithinAt) ?_
    intro x hx
    have hx := interior_subset hx
    rw [(hder x hx).deriv]
    have hα := hA x hx
    have hβ := hB x hx
    rw [Real.norm_eq_abs] at hα hβ
    have hp2 : p2 x = x * (p x + c) / (1 - x ^ 2) * (p x - c)
        + -((1 - x ^ 2) * p x - (d + 2) * x) / (1 - x ^ 2) * p1 x := by
      have := hW x hx
      field_simp
      linear_combination h.ode x (hsub hx) + x * hc
    generalize x * (p x + c) / (1 - x ^ 2) = α at hα hp2
    generalize -((1 - x ^ 2) * p x - (d + 2) * x) / (1 - x ^ 2) = β at hβ hp2
    rw [hp2]
    generalize p x - c = v
    generalize p1 x = w
    have hE := Real.exp_pos (-K * x)
    have key : 2 * v * w + 2 * w * (α * v + β * w) ≤ K * (v ^ 2 + w ^ 2) := by
      obtain ⟨a1, a2⟩ := abs_le.mp hα
      obtain ⟨b1, b2⟩ := abs_le.mp hβ
      rw [hK]
      nlinarith [sq_nonneg (v - w), mul_nonneg (by linarith : 0 ≤ A - α) (sq_nonneg (v + w)),
        mul_nonneg (by linarith : 0 ≤ A + α) (sq_nonneg (v - w)),
        mul_nonneg (by linarith : 0 ≤ B - β) (sq_nonneg w),
        mul_nonneg (by linarith : 0 ≤ B) (sq_nonneg v)]
    nlinarith [mul_le_mul_of_nonneg_right key hE.le]
  have hle := hanti (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) h01
  have hF0 : F z0 = 0 := by simp only [hF]; rw [hpc, hp0]; ring
  rw [hF0] at hle
  simp only [hF] at hle
  have hE := Real.exp_pos (-K * z1)
  have : (p z1 - c) ^ 2 + p1 z1 ^ 2 ≤ 0 := by
    by_contra hcon
    have := mul_pos (not_le.mp hcon) hE
    linarith
  have : (p z1 - c) ^ 2 = 0 := by nlinarith [sq_nonneg (p z1 - c), sq_nonneg (p1 z1)]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

lemma const_of_contact (hd : 0 < d) (hκ : 0 ≤ κ) (h : SlopeProfile d κ p p1 p2 u) {z0 : ℝ}
    (h0 : z0 ∈ Ioo (-1 : ℝ) 1) (hsq : p z0 ^ 2 = κ ^ 2) : ∀ z ∈ Icc (-1 : ℝ) 1, p z = p z0 := by
  have habs := abs_le_kappa hd hκ h
  have hnhds : Icc (-1 : ℝ) 1 ∈ nhds z0 := Icc_mem_nhds h0.1 h0.2
  have hp0 : p1 z0 = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
    · have : IsLocalMax p z0 := by
        filter_upwards [hnhds] with x hx
        rw [hs]; exact (abs_le.mp (habs x hx)).2
      exact this.hasDerivAt_eq_zero (h.hp z0 h0)
    · have : IsLocalMin p z0 := by
        filter_upwards [hnhds] with x hx
        rw [hs]; exact (abs_le.mp (habs x hx)).1
      exact this.hasDerivAt_eq_zero (h.hp z0 h0)
  have hin : ∀ z ∈ Ioo (-1 : ℝ) 1, p z = p z0 := by
    intro z hz
    rcases le_total z0 z with hle | hle
    · exact const_right h hsq h0 hz hle rfl hp0
    · have := const_right h.reflect (c := -p z0) (z0 := -z0) (z1 := -z) (by rw [neg_sq, hsq])
        (neg_mem_ioo h0) (neg_mem_ioo hz) (by linarith) (by simp) (by simpa using hp0)
      simp only [neg_neg] at this
      linarith
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  have : EqOn p (fun _ => p z0) (Icc (-1) 1) := by
    refine EqOn.of_subset_closure (s := Ioo (-1 : ℝ) 1) hin h.cp continuousOn_const
      Ioo_subset_Icc_self hcl.ge
  exact this

lemma slope_right (hd : 0 < d) (h : SlopeProfile d κ p p1 p2 u)
    (hq : ∀ z ∈ Ioo (-1 : ℝ) 1, p z ^ 2 < κ ^ 2) :
    ∀ z ∈ Ico (0 : ℝ) 1, 0 < p1 z ∧ p1 z < (κ ^ 2 - p z ^ 2) / 2 := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  have hsubo : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num)
  have cp := h.cp.mono hsub
  have cp1 := h.cp1.mono hsub
  have cu := h.cu.mono hsub
  have cW := (continuous_weight (r := d / 2 + 1) (by positivity)).continuousOn (s := Icc (0 : ℝ) 1)

  have hN : StrictAntiOn (fun z => (1 - z ^ 2) ^ (d / 2 + 1) * Real.exp (u z) * p1 z)
      (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := hsubo hx
    have hD := ((has_deriv_at_weight (d / 2 + 1) hx').mul (h.hu x hx').exp).mul (h.hp1 x hx')
    have hX : 0 < (1 - x ^ 2) ^ (d / 2 + 1 - 1) := Real.rpow_pos_of_pos (one_sub_sq_pos hx') _
    have hval : HasDerivAt (fun z => (1 - z ^ 2) ^ (d / 2 + 1) * Real.exp (u z) * p1 z)
        (-(x * (κ ^ 2 - p x ^ 2) * ((1 - x ^ 2) ^ (d / 2 + 1 - 1) * Real.exp (u x)))) x := by
      refine hD.congr_deriv ?_
      have hs := weight_rpow_succ (d / 2 + 1) hx'
      have ho := h.ode x hx'
      simp only [Pi.mul_apply]
      rw [hs]
      generalize (1 - x ^ 2) ^ (d / 2 + 1 - 1) = X
      linear_combination (X * Real.exp (u x)) * ho
    rw [hval.deriv]
    have h1 : 0 < κ ^ 2 - p x ^ 2 := by linarith [hq x hx']
    have h2 := hx.1
    have h3 := Real.exp_pos (u x)
    have : 0 < x * (κ ^ 2 - p x ^ 2) * ((1 - x ^ 2) ^ (d / 2 + 1 - 1) * Real.exp (u x)) := by
      positivity
    linarith

  have hM : StrictMonoOn (fun z => (1 - z ^ 2) ^ (d / 2 + 1) * (p1 z - (κ ^ 2 - p z ^ 2) / 2))
      (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := hsubo hx
    have hX : 0 < (1 - x ^ 2) ^ (d / 2 + 1 - 1) := Real.rpow_pos_of_pos (one_sub_sq_pos hx') _
    have hD := (has_deriv_at_weight (d / 2 + 1) hx').mul
      ((h.hp1 x hx').sub ((((h.hp x hx').pow 2).const_sub (κ ^ 2)).div_const 2))
    have hval : HasDerivAt
        (fun z => (1 - z ^ 2) ^ (d / 2 + 1) * (p1 z - (κ ^ 2 - p z ^ 2) / 2))
        (d / 2 * x * (1 - x ^ 2) ^ (d / 2 + 1 - 1) * (κ ^ 2 - p x ^ 2)) x := by
      refine hD.congr_deriv ?_
      have hs := weight_rpow_succ (d / 2 + 1) hx'
      have ho := h.ode x hx'
      simp only [Pi.sub_apply, Pi.pow_apply]
      rw [hs]
      generalize (1 - x ^ 2) ^ (d / 2 + 1 - 1) = X
      push_cast
      linear_combination X * ho
    rw [hval.deriv]
    have h1 : 0 < κ ^ 2 - p x ^ 2 := by linarith [hq x hx']
    have h2 := hx.1
    positivity
  intro z hz
  have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hW1 : (1 - (1 : ℝ) ^ 2) ^ (d / 2 + 1) = 0 := weight_at_endpoint (by positivity) (by norm_num)
  have hWz : 0 < (1 - z ^ 2) ^ (d / 2 + 1) :=
    Real.rpow_pos_of_pos (one_sub_sq_pos ⟨by linarith [hz.1], hz.2⟩) _
  have e1 := hN hzI h1I hz.2
  have e2 := hM hzI h1I hz.2
  simp only [hW1, zero_mul] at e1 e2
  refine ⟨pos_of_mul_pos_right e1 (by positivity), ?_⟩
  have := neg_of_mul_neg_right e2 hWz.le
  linarith

lemma slope_both (hd : 0 < d) (h : SlopeProfile d κ p p1 p2 u)
    (hq : ∀ z ∈ Ioo (-1 : ℝ) 1, p z ^ 2 < κ ^ 2) :
    ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < p1 z ∧ p1 z < (κ ^ 2 - p z ^ 2) / 2 := by
  intro z hz
  rcases le_total 0 z with h0 | h0
  · exact slope_right hd h hq z ⟨h0, hz.2⟩
  · have := slope_right hd h.reflect (fun x hx => by simpa using hq _ (neg_mem_ioo hx)) (-z)
      ⟨by linarith, by linarith [hz.1]⟩
    simpa using this

lemma SlopeProfile.of_cont_diff_on (hp : ContDiffOn ℝ 2 p (Icc (-1) 1))
    (cu : ContinuousOn u (Icc (-1) 1)) (hu : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (p z) z)
    (h5 : ∀ z ∈ Ioo (-1 : ℝ) 1, (1 - z ^ 2) * deriv (deriv p) z
      + ((1 - z ^ 2) * p z - (d + 2) * z) * deriv p z = z * (p z ^ 2 - κ ^ 2)) :
    SlopeProfile d κ p (derivWithin p (Icc (-1) 1)) (deriv (deriv p)) u := by
  have hoi : ContDiffOn ℝ 2 p (Ioo (-1) 1) := hp.mono Ioo_subset_Icc_self
  have hE : ∀ z ∈ Ioo (-1 : ℝ) 1, derivWithin p (Icc (-1) 1) z = deriv p z := fun z hz =>
    derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  refine ⟨hp.continuousOn, hp.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num))
    (by norm_num), cu, ?_, ?_, hu, ?_⟩
  · intro z hz
    rw [hE z hz]
    exact ((hoi.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt
  · intro z hz
    have hd1 : ContDiffOn ℝ 1 (deriv p) (Ioo (-1) 1) :=
      hoi.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have := ((hd1.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx using hE x hx
  · intro z hz
    rw [hE z hz]
    exact h5 z hz

def slopeEquation (d κ : ℝ) (p : ℝ → ℝ) : Prop := ∀ z ∈ Ioo (-1 : ℝ) 1,
  (1 - z ^ 2) * deriv (deriv p) z + ((1 - z ^ 2) * p z - (d + 2) * z) * deriv p z
    = z * (p z ^ 2 - κ ^ 2)

lemma exists_primitive (hp : ContinuousOn p (Icc (-1) 1)) :
    ∃ u : ℝ → ℝ, ∀ z ∈ Icc (-1 : ℝ) 1, HasDerivAt u (p z) z := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  set g : ℝ → ℝ := IccExtend hle ((Icc (-1 : ℝ) 1).restrict p) with hg
  have cg : Continuous g := (continuousOn_iff_continuous_restrict.mp hp).Icc_extend'
  refine ⟨fun z => ∫ x in (0 : ℝ)..z, g x, fun z hz => ?_⟩
  have := cg.integral_hasStrictDerivAt 0 z |>.hasDerivAt
  rwa [show g z = p z by rw [hg, IccExtend_of_mem hle _ hz]; rfl] at this

theorem profile_abs_le (hd : 0 < d) (hκ : 0 ≤ κ) (hp : ContDiffOn ℝ 2 p (Icc (-1) 1))
    (h5 : slopeEquation d κ p) : ∀ z ∈ Icc (-1 : ℝ) 1, |p z| ≤ κ := by
  obtain ⟨u, hu'⟩ := exists_primitive hp.continuousOn
  have cu : ContinuousOn u (Icc (-1) 1) := fun z hz => (hu' z hz).continuousAt.continuousWithinAt
  have hu : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (p z) z := fun z hz =>
    hu' z (Ioo_subset_Icc_self hz)
  exact abs_le_kappa hd hκ (SlopeProfile.of_cont_diff_on hp cu hu h5)

lemma sq_lt_of_not_const (hd : 0 < d) (hκ : 0 ≤ κ) (h : SlopeProfile d κ p p1 p2 u)
    (h1 : ¬ ∀ z ∈ Icc (-1 : ℝ) 1, p z = κ) (h2 : ¬ ∀ z ∈ Icc (-1 : ℝ) 1, p z = -κ) :
    ∀ z ∈ Ioo (-1 : ℝ) 1, p z ^ 2 < κ ^ 2 := by
  intro z0 hz0
  have hle : p z0 ^ 2 ≤ κ ^ 2 :=
    sq_le_sq' (abs_le.mp (abs_le_kappa hd hκ h z0 (Ioo_subset_Icc_self hz0))).1
      (abs_le.mp (abs_le_kappa hd hκ h z0 (Ioo_subset_Icc_self hz0))).2
  refine lt_of_le_of_ne hle fun heq => ?_
  have hc := const_of_contact hd hκ h hz0 heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hs | hs
  · exact h1 fun z hz => (hc z hz).trans hs
  · exact h2 fun z hz => (hc z hz).trans hs

theorem profile_trichotomy (hd : 0 < d) (hκ : 0 ≤ κ) (hp : ContDiffOn ℝ 2 p (Icc (-1) 1))
    (h5 : slopeEquation d κ p) :
    (∀ z ∈ Icc (-1 : ℝ) 1, p z = κ) ∨ (∀ z ∈ Icc (-1 : ℝ) 1, p z = -κ) ∨
      ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < deriv p z ∧ deriv p z < (κ ^ 2 - p z ^ 2) / 2 := by
  obtain ⟨u, hu'⟩ := exists_primitive hp.continuousOn
  have cu : ContinuousOn u (Icc (-1) 1) := fun z hz => (hu' z hz).continuousAt.continuousWithinAt
  have hu : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (p z) z := fun z hz =>
    hu' z (Ioo_subset_Icc_self hz)
  have h := SlopeProfile.of_cont_diff_on hp cu hu h5
  by_cases h1 : ∀ z ∈ Icc (-1 : ℝ) 1, p z = κ
  · exact Or.inl h1
  by_cases h2 : ∀ z ∈ Icc (-1 : ℝ) 1, p z = -κ
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr fun z hz => ?_)
  have := slope_both hd h (sq_lt_of_not_const hd hκ h h1 h2) z hz
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] at this

def logProfileEquation (d κ c : ℝ) (u : ℝ → ℝ) : Prop := ∀ z ∈ Ioo (-1 : ℝ) 1,
  (1 - z ^ 2) * deriv (deriv u) z - d * z * deriv u z + (1 - z ^ 2) * deriv u z ^ 2 / 2
    + d * u z + κ ^ 2 * z ^ 2 / 2 = c

lemma slope_equation_of_log_profile {c : ℝ} (hu : ContDiffOn ℝ ∞ u (Icc (-1) 1)) (he : logProfileEquation d κ c u) :
    slopeEquation d κ (derivWithin u (Icc (-1) 1)) := by
  have hoi : ContDiffOn ℝ 3 u (Ioo (-1) 1) :=
    contDiffOn_infty.mp (hu.mono Ioo_subset_Icc_self) 3
  have hd1 : ContDiffOn ℝ 2 (deriv u) (Ioo (-1) 1) :=
    hoi.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv u)) (Ioo (-1) 1) :=
    hd1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  intro z hz
  have hn : Ioo (-1 : ℝ) 1 ∈ nhds z := Ioo_mem_nhds hz.1 hz.2
  have hE : derivWithin u (Icc (-1) 1) =ᶠ[nhds z] deriv u := by
    filter_upwards [hn] with x hx using derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  rw [hE.eq_of_nhds, hE.deriv_eq, hE.deriv.deriv_eq]
  have D0 := ((hoi.differentiableOn (by norm_num)).differentiableAt hn).hasDerivAt
  have D1 := ((hd1.differentiableOn (by norm_num)).differentiableAt hn).hasDerivAt
  have D2 := ((hd2.differentiableOn (by norm_num)).differentiableAt hn).hasDerivAt
  have hW : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hl : HasDerivAt (fun z : ℝ => d * z) d z := by
    simpa using (hasDerivAt_id z).const_mul d
  have hz2 : HasDerivAt (fun z : ℝ => κ ^ 2 * z ^ 2 / 2) (κ ^ 2 * z) z :=
    (((hasDerivAt_pow 2 z).const_mul (κ ^ 2)).div_const 2).congr_deriv (by push_cast; ring)
  have hL := ((((hW.mul D2).sub (hl.mul D1)).add ((hW.mul (D1.pow 2)).div_const 2)).add
    (D0.const_mul d)).add hz2
  have hR : HasDerivAt (fun _ : ℝ => c) 0 z := hasDerivAt_const z c
  have := hL.unique (hR.congr_of_eventuallyEq (by
    filter_upwards [hn] with x hx
    simpa using he x hx))
  simp only [Pi.pow_apply] at this
  push_cast at this
  linear_combination this

theorem no_increasing_slope (hd : 0 < d) {c : ℝ}
    (cu : ContinuousOn u (Icc (-1) 1)) (cp : ContinuousOn p (Icc (-1) 1))
    (hu : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (p z) z)
    (hp : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt p (p1 z) z)
    (pre : ∀ z ∈ Ioo (-1 : ℝ) 1, (1 - z ^ 2) * p1 z - d * z * p z + (1 - z ^ 2) * p z ^ 2 / 2
      + d * u z + κ ^ 2 * z ^ 2 / 2 = c)
    (hpos : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < p1 z)
    (north : ∀ z ∈ Ioo (0 : ℝ) 1, u (-z) < u z) : False := by
  set R : ℝ → ℝ := fun z => (1 - z ^ 2) ^ (d / 2) * Real.exp ((u z + u (-z)) / 2) *
    ((u z - u (-z)) - z * (p z + p (-z))) with hR
  have sub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have mneg : MapsTo (fun z : ℝ => -z) (Icc (0 : ℝ) 1) (Icc (-1) 1) := fun z hz =>
    neg_mem_icc (sub hz)
  have cun : ContinuousOn (fun z => u (-z)) (Icc (0 : ℝ) 1) := cu.comp continuousOn_neg mneg
  have cpn : ContinuousOn (fun z => p (-z)) (Icc (0 : ℝ) 1) := cp.comp continuousOn_neg mneg
  have cR : ContinuousOn R (Icc 0 1) := by
    refine ((continuous_weight (by positivity)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (((cu.mono sub).add cun).div_const 2))).mul ?_
    exact ((cu.mono sub).sub cun).sub (continuousOn_id.mul ((cp.mono sub).add cpn))
  have hmono : StrictMonoOn p (Ioo (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun z hz => (hp z hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [(hp z hz).deriv]; exact hpos z hz
  have dR : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt R ((1 - z ^ 2) ^ (d / 2) *
      Real.exp ((u z + u (-z)) / 2) * ((p z - p (-z)) / 2) * (u z - u (-z))) z := by
    intro z hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    have hn : -z ∈ Ioo (-1 : ℝ) 1 := neg_mem_ioo hz'
    have U := hu z hz'
    have P := hp z hz'
    have Un : HasDerivAt (fun z => u (-z)) (-p (-z)) z := by
      simpa using (hu (-z) hn).scomp z (hasDerivAt_neg z)
    have Pn : HasDerivAt (fun z => p (-z)) (-p1 (-z)) z := by
      simpa using (hp (-z) hn).scomp z (hasDerivAt_neg z)
    have E := ((U.add Un).div_const 2).exp
    have H := (U.sub Un).sub ((hasDerivAt_id z).mul (P.add Pn))
    have T := ((has_deriv_at_weight (d / 2) hz').mul E).mul H
    refine T.congr_deriv ?_
    have e1 := pre z hz'
    have e2 := pre (-z) hn
    have w := weight_rpow_succ (d / 2) hz'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    rw [w]
    have e2' : (1 - z ^ 2) * p1 (-z) + d * z * p (-z) + (1 - z ^ 2) * p (-z) ^ 2 / 2
      + d * u (-z) + κ ^ 2 * z ^ 2 / 2 = c := by
      have : (-z) ^ 2 = z ^ 2 := by ring
      rw [this] at e2; linarith
    linear_combination (-(z * (1 - z ^ 2) ^ (d / 2 - 1) * Real.exp ((u z + u (-z)) / 2))) *
      (e1 - e2')
  have hS : StrictMonoOn R (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cR fun z hz => ?_
    rw [interior_Icc] at hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    rw [(dR z hz).deriv]
    have h1 : p (-z) < p z := hmono (neg_mem_ioo hz') hz' (by linarith [hz.1])
    have h2 := north z hz
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (one_sub_sq_pos hz') _) (Real.exp_pos _))
      (by linarith)) (by linarith)
  have h := hS (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have r0 : R 0 = 0 := by simp [hR]
  have r1 : R 1 = 0 := by
    simp only [hR]; rw [weight_at_endpoint (by positivity) (by norm_num)]; ring
  rw [r0, r1] at h
  exact lt_irrefl _ h

theorem mirror_classification (hd : 0 < d) (hκ : 0 ≤ κ) {c : ℝ}
    (hu : ContDiffOn ℝ ∞ u (Icc (-1) 1)) (he : logProfileEquation d κ c u)
    (north : ∀ z ∈ Ioo (0 : ℝ) 1, u (-z) < u z) :
    (∀ z ∈ Icc (-1 : ℝ) 1, derivWithin u (Icc (-1) 1) z = κ) ∨
      ∀ z ∈ Icc (-1 : ℝ) 1, derivWithin u (Icc (-1) 1) z = -κ := by
  have hU : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hdu : DifferentiableOn ℝ u (Icc (-1) 1) := hu.differentiableOn (by norm_num)
  have hps : ContDiffOn ℝ ∞ (derivWithin u (Icc (-1) 1)) (Icc (-1) 1) :=
    ((contDiffOn_infty_iff_derivWithin hU).mp hu).2
  have hp2 : ContDiffOn ℝ 2 (derivWithin u (Icc (-1) 1)) (Icc (-1) 1) := contDiffOn_infty.mp hps 2
  have hu' : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (derivWithin u (Icc (-1) 1) z) z := by
    intro z hz
    have hn := Icc_mem_nhds hz.1 hz.2
    rw [derivWithin_of_mem_nhds hn]
    exact (hdu.differentiableAt hn).hasDerivAt
  rcases profile_trichotomy hd hκ hp2 (slope_equation_of_log_profile hu he) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  have hp' : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt (derivWithin u (Icc (-1) 1))
      (deriv (derivWithin u (Icc (-1) 1)) z) z := fun z hz =>
    ((hp2.differentiableOn (by norm_num)).differentiableAt
      (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
  refine no_increasing_slope (κ := κ) (c := c) hd hu.continuousOn hps.continuousOn hu' hp' ?_
    (fun z hz => (h z hz).1) north
  intro z hz
  have hn : Ioo (-1 : ℝ) 1 ∈ nhds z := Ioo_mem_nhds hz.1 hz.2
  have hE : derivWithin u (Icc (-1) 1) =ᶠ[nhds z] deriv u := by
    filter_upwards [hn] with x hx using derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  rw [hE.deriv_eq, hE.eq_of_nhds]
  exact he z hz
end

section
open Set
open scoped ContDiff

variable {d : ℕ} {k : ℝ}

theorem log_profile_affine {u : ℝ → ℝ} {D c : ℝ} (hd : 0 < D) (hk : 0 ≤ k)
    (hu : ContDiffOn ℝ ∞ u (Icc (-1) 1)) (e : logProfileEquation D k c u)
    (north : 0 < k → ∀ t ∈ Ioo (0 : ℝ) 1, u (-t) < u t) :
    ∃ s, (s = k ∨ s = -k) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, u t = u 0 + s*t := by
  let I := Icc (-1 : ℝ) 1
  have U : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hs : (∀ t ∈ I, derivWithin u I t = k) ∨ ∀ t ∈ I, derivWithin u I t = -k := by
    rcases hk.eq_or_lt with h|h
    · left
      have hp := ((contDiffOn_infty_iff_derivWithin U).mp hu).2
      intro t ht
      have b := profile_abs_le hd hk (contDiffOn_infty.mp hp 2) (slope_equation_of_log_profile hu e) t ht
      exact le_antisymm (le_trans (le_abs_self _) b) (by linarith [(abs_le.mp b).1])
    exact mirror_classification hd hk hu e (north h)
  obtain ⟨s,hk',hs'⟩ : ∃ s, (s=k ∨ s= -k) ∧ ∀ t ∈ I, derivWithin u I t = s := by
    rcases hs with h|h
    · exact ⟨k,.inl rfl,h⟩
    exact ⟨-k,.inr rfl,h⟩
  refine ⟨s,hk',?_⟩
  have H : ∀ t ∈ I, HasDerivWithinAt (fun t => u t - s*t) 0 I t := by
    intro t ht
    have H := (hu.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    rw [hs' t ht] at H
    exact (H.sub ((hasDerivWithinAt_id t I).const_mul s)).congr_deriv (by ring)
  have hc := constant_of_derivWithin_zero (fun t ht => (H t ht).differentiableWithinAt)
    (fun t ht => (H t (Ico_subset_Icc_self ht)).derivWithin (U t (Ico_subset_Icc_self ht)))
  intro t ht
  linarith [hc t ht,hc 0 ⟨by norm_num,by norm_num⟩]

lemma abs_height_le_one (x : unitSphere d) : |height x| ≤ 1 := by
  have h := PiLp.norm_apply_le x.val 0
  simpa [Real.norm_eq_abs, height, show ‖x.val‖ = 1 from mem_sphere_zero_iff_norm.mp x.property] using h
end

end TiltedSphere
