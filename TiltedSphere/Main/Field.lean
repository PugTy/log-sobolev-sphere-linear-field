import TiltedSphere.Main.Tilt
import TiltedSphere.Main.SharpTilt
import TiltedSphere.Symmetry.Reflection

/-! A reflection controls the mixed term in the radial differential equation. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

private lemma hemisphere (a : ambientSpace d) {G : ambientSpace d → ℝ}
    (g : ContDiff ℝ ∞ G) {L r : ℝ} (p : 0 ≤ L) (h : L < ‖a‖)
    (l : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (hr : 0 < r) :
    0 ≤ ⟪a,avgR (fieldR a + G) r⟫ := by
  have k := p.trans_lt h
  let e : unitSphere d := ⟨‖a‖⁻¹ • a, by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) (norm_pos_iff.mp k)⟩
  have ae : ‖a‖ • e.val = a := smul_inv_smul₀ k.ne' _
  let F := fieldR a + G
  have c : Continuous F := (innerSL ℝ a).continuous.add g.continuous
  have w : Continuous (wt F r) := by unfold wt; fun_prop
  have z : Continuous (axisHeight e) := by unfold axisHeight; fun_prop
  have lip : LipschitzWith ⟨L,p⟩ G :=
    lipschitzWith_of_nnnorm_fderiv_le (g.differentiable (by simp)) l
  change 0 ≤ ⟪a,avgR F r⟫
  rw [avgR,real_inner_smul_right]
  apply mul_nonneg (inv_nonneg.mpr (mass_pos c r).le)
  rw [← ae,posR,momentR,real_inner_smul_left,inner_r _ w]
  apply mul_nonneg k.le
  simp_rw [mul_comm (wt F r _)]
  change 0 ≤ ∫ x, axisHeight e x * wt F r x ∂sigma d
  rw [integral_pair_positive (act_cont (mirror e)) (sigma_invariant _) z w (mirror_axis e)]
  apply integral_nonneg
  intro x
  dsimp only [Pi.zero_apply]
  rcases le_total (axisHeight e x) 0 with t|t
  · rw [max_eq_right t,zero_mul]
  refine mul_nonneg (le_max_right _ _) (sub_nonneg.mpr ?_)
  have b := lip.dist_le_mul (r • x.val) (r • mirror e x.val)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,mirror_dist,abs_of_nonneg t,Real.dist_eq] at b
  have A (s : unitSphere d) : fieldR a (r • s.val) = r*(‖a‖*axisHeight e s) := by
    unfold fieldR axisHeight
    rw [real_inner_smul_right,← ae,real_inner_smul_left,norm_smul,norm_val_eq_one,
      Real.norm_eq_abs,abs_of_pos k,mul_one]
  unfold wt F
  rw [Real.exp_le_exp,Pi.add_apply,Pi.add_apply,A x,A (act (mirror e) x),mirror_axis]
  change |G (r • x.val) - G (r • (act (mirror e) x).val)| ≤ L * _ at b
  linarith only [(abs_sub_le_iff.mp b).2,mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr h.le)) t]

private lemma mixed (a M y : ambientSpace d) (k : 0 < ‖a‖) (m : ‖M‖ ≤ 1)
    (h : 0 ≤ ⟪a,M⟫) : -(‖a‖*‖y‖^2) ≤ 2*⟪y,M⟫*⟪a,y⟫ := by
  have b := abs_real_inner_le_norm y (a - ‖a‖ • M)
  have t := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,inner_sub_right,real_inner_smul_right,real_inner_comm a y,mul_pow,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos k,real_inner_smul_right] at t
  have u : (‖a‖*‖M‖)^2 ≤ ‖a‖^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right k.le m) 2
  apply le_of_mul_le_mul_left _ k
  linarith only [t,mul_le_mul_of_nonneg_left u (sq_nonneg ‖y‖),
    mul_nonneg (sq_nonneg ‖y‖) (mul_nonneg k.le h),
    sq_nonneg (⟪a,y⟫ + ‖a‖*⟪y,M⟫)]

private lemma drag (hd : 0 < d) (a : ambientSpace d) {r : ℝ} (hr : 0 ≤ r) :
    r*‖a‖ ≤ d + r*⟪a,avgR (fieldR a) r⟫ := by
  have h := damping hd a hr
  dsimp only at h
  obtain ⟨u,v⟩ := h
  have n : (1:ℝ) ≤ d := by exact_mod_cast hd
  field_simp at u v
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr n)
    (show 0 ≤ r*⟪a,avgR (fieldR a) r⟫ by linarith)]

private lemma smooth_field (hd : 0 < d) (a : ambientSpace d) {G : ambientSpace d → ℝ}
    (g : ContDiff ℝ ∞ G) {L : ℝ} (p : 0 ≤ L) (h : L < ‖a‖)
    (l : ∀ x, ‖fderiv ℝ G x‖ ≤ L) :
    ‖mean a (fun x => G x.val) - mean a 0‖ ≤ 2*L/‖a‖ := by
  let F := fieldR a + G
  let U := sqDistR F (fieldR a)
  have f : ContDiff ℝ ∞ (fieldR a) := (innerSL ℝ a).contDiff
  have c : ContDiff ℝ ∞ F := f.add g
  have k := p.trans_lt h
  have e := displacement_d c f
  have u : Continuous U := continuous_iff_continuousAt.mpr fun r => (e r).continuousAt
  obtain ⟨r,hr,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) u.continuousOn
  suffices U r ≤ (2*L/‖a‖)^2 by
    have b : ‖avgR F 1 - avgR (fieldR a) 1‖ ≤ 2*L/‖a‖ :=
      le_of_sq_le_sq ((m (right_mem_Icc.mpr zero_le_one)).trans this) (by positivity)
    simpa [mean,avgR,F,fieldR,massR,posR,momentR,wt] using b
  by_cases z : U r ≤ 0
  · exact z.trans (sq_nonneg _)
  have t : 0 < r := lt_of_le_of_ne hr.1 fun eq =>
    z (by rw [← eq]; exact (origin _ _).le)
  have V : 0 ≤ rateR F (fieldR a) r := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (e r)).1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds t)] with s sr hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (m ⟨le_of_lt hs,(le_of_lt sr).trans hr.2⟩))
      (sub_nonpos.mpr (le_of_lt sr))
  let M := avgR F r
  let y := M - avgR (fieldR a) r
  have Y : 0 < ‖y‖ := by
    have j : 0 < ‖y‖^2 := lt_of_not_ge z
    nlinarith [norm_nonneg y]
  have b := mixed a M y k (avg_norm c.continuous r) (hemisphere a g p h l t)
  have j : kick F G r y ≤ L*‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (kick_bound c.continuous g l r y).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
  have o := difference a g r
  dsimp only at o
  field_simp at o
  have B : ‖y‖ ≤ 2*L/‖a‖ := by
    rw [le_div_iff₀ k]
    apply le_of_mul_le_mul_left _ (mul_pos t Y)
    unfold y M F at *
    linarith only [o,mul_nonneg t.le V,mul_le_mul_of_nonneg_left b t.le,
      mul_le_mul_of_nonneg_left j t.le,mul_le_mul_of_nonneg_right (drag hd a t.le)
        (sq_nonneg ‖avgR (fieldR a + G) r - avgR (fieldR a) r‖)]
  exact pow_le_pow_left₀ Y.le B 2

theorem field_displacement (hd : 0 < d) {g : unitSphere d → ℝ} {L : ℝ} (p : 0 ≤ L)
    (u : ∀ s t, |g s - g t| ≤ L * dist s t) {a : ambientSpace d} (k : 0 < ‖a‖) :
    ‖mean a g - mean a 0‖ ≤ 2*L/‖a‖ := by
  have h : LipschitzWith ⟨L,p⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using u x y
  rcases lt_or_ge L ‖a‖ with b|b
  · obtain ⟨G,c,l,w,e⟩ := approx_tilt h
    have t := mean_limit a h.continuous (u:=fun i x => G i x.val)
      (fun i => (c i).continuous.comp continuous_subtype_val) L w e
    exact le_of_tendsto (t.sub_const (mean a 0)).norm
      (Eventually.of_forall fun i => smooth_field hd a (c i) p b (l i))
  refine (norm_sub_le _ _).trans ((add_le_add (mean_norm a h.continuous)
    (mean_norm a (g:=0) continuous_const)).trans ?_)
  rw [le_div_iff₀ k]
  linarith

/-- Reversing a field of length t² to length t rules out every smaller coefficient. -/
theorem field_optimal (hd : 0 < d) (c : ℝ) (hc : c < 2) :
    ∃ (a : ambientSpace d) (g : unitSphere d → ℝ) (L : ℝ),
      0 < ‖a‖ ∧ 0 < L ∧ (∀ s u, |g s - g u| ≤ L * dist s u) ∧
      c*L/‖a‖ < ‖mean a g - mean a 0‖ := by
  let e := pole d
  let v : unitSphere d := ⟨-e.val,by simp⟩
  let t := max 1 ((2*d+2:ℝ)/(2-c)) + 1
  have ht : 1 < t := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have p : 0 < t := by linarith
  have q : (2*d+2:ℝ)/(2-c) < t := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  rw [div_lt_iff₀ (by linarith : 0 < 2-c)] at q
  let a := t^2 • e.val
  let L := t^2+t
  let g := fun x : unitSphere d => -(L * ⟪e.val,x.val⟫)
  have lp : 0 < L := by unfold L; positivity
  have k : ‖a‖ = t^2 := by simp [a,norm_smul]
  refine ⟨a,g,L,by rw [k]; positivity,lp,?_,?_⟩
  · intro s u
    unfold g
    rw [neg_sub_neg,abs_sub_comm,← mul_sub,← inner_sub_right,abs_mul,abs_of_pos lp]
    apply mul_le_mul_of_nonneg_left _ lp.le
    simpa only [norm_val_eq_one,one_mul,Subtype.dist_eq,dist_eq_norm] using
      abs_real_inner_le_norm e.val (s.val-u.val)
  have E (x : unitSphere d) : ⟪a,x.val⟫ + g x = ⟪v.val,t • x.val⟫ := by
    simp only [a,g,v,L,real_inner_smul_left,real_inner_smul_right,inner_neg_left]
    ring
  have A : mean a g = avgR (fieldR v.val) t := by
    simp [mean,avgR,massR,posR,momentR,wt,fieldR,E]
  have B : mean a 0 = avgR (fieldR e.val) (t^2) := by
    simp [mean,a,avgR,massR,posR,momentR,wt,fieldR,real_inner_smul_left,real_inner_smul_right]
  rw [k,A,B,norm_sub_rev,div_lt_iff₀ (by positivity)]
  have i := drag hd e.val (sq_nonneg t)
  have j := drag hd v.val p.le
  rw [norm_val_eq_one,mul_one] at i j
  rw [show v.val = -e.val from rfl,inner_neg_left] at j
  have b := real_inner_le_norm e.val
    (avgR (fieldR e.val) (t^2) - avgR (fieldR v.val) t)
  rw [inner_sub_right,norm_val_eq_one,one_mul] at b
  unfold L
  change _ < ‖avgR (fieldR e.val) (t^2) - avgR (fieldR (-e.val)) t‖ * t^2
  unfold v at b
  linarith only [i,mul_le_mul_of_nonneg_left j p.le,
    mul_le_mul_of_nonneg_left b (sq_nonneg t),mul_lt_mul_of_pos_left q p,
    mul_lt_mul_of_pos_left hc p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sub_nonneg.mpr ht.le)]

end TiltedSphere.Spin
