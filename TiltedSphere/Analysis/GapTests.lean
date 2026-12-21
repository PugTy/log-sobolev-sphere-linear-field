import TiltedSphere.Basic.Stability
import TiltedSphere.Main.TheoremOne

/-! Transform the eigenvalue equation into identities for exponential moments. Use barriers to force the test integrals to vanish. -/

noncomputable section
namespace TiltedSphere

section
open Set Filter Topology

namespace Spectral.Gap

def op (n a K q : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  -(x*(1-x))*deriv (deriv u) x + (n*x-a)*deriv u x + (K*(x*(1-x))+q)*u x

variable {n a K q x : ℝ} {u : ℝ → ℝ}

lemma at_min (ha : 0 ≤ a) (hn : a < n) (hx : x ∈ Icc (0:ℝ) 1)
    (h : IsMinOn u (Icc 0 1) x) (c : ContDiff ℝ 2 u) (e : u x = 0) :
    op n a K q u x ≤ 0 := by
  unfold op
  rw [e,mul_zero,add_zero]
  have d := (c.differentiable (by norm_num) x).hasDerivAt
  rcases hx.1.eq_or_lt with rfl|l
  · have b : 0 ≤ deriv u 0 := by
      apply ge_of_tendsto d.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
      change 0 < t at ht
      change t < 1 at ht'
      rw [zero_add,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (h ⟨ht.le,ht'.le⟩))
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) b
  rcases hx.2.eq_or_lt with rfl|r
  · have b : deriv u 1 ≤ 0 := by
      apply le_of_tendsto d.tendsto_slope_zero_left
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht ht'
      change t < 0 at ht
      change -1 < t at ht'
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le)
        (sub_nonneg.mpr (h ⟨by linarith,by linarith⟩))
    simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn.le) b
  have m := h.isLocalMin (Icc_mem_nhds l r)
  have p : IsLocalMin (fun t => u (x+t)) 0 := by
    have j := (continuous_const.add continuous_id : Continuous (fun t : ℝ => x+t)).tendsto 0
    simpa [IsLocalMin,IsMinFilter] using (j.eventually (show ∀ᶠ y in 𝓝 (x+0), u (x+0) ≤ u y by simpa using m))
  have b := second_at_minimum p ((c.comp (contDiff_const.add contDiff_id)).contDiffAt)
  rw [show deriv (fun t => u (x+t)) = fun t => deriv u (x+t) from
    funext (deriv_comp_const_add u x),deriv_comp_const_add,add_zero] at b
  rw [m.hasDerivAt_eq_zero d,mul_zero,add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by nlinarith)) b

def barrier (n K x : ℝ) := 1+2*(n+1)/K-x*(1-x)

lemma barrier_pos (hn : 0 < n) (hk : 0 < K) (x : ℝ) : 0 < barrier n K x := by
  unfold barrier
  nlinarith [sq_nonneg (2*x-1),show 0 < 2*(n+1)/K by positivity]

lemma barrier_strict (ha : 0 ≤ a) (pos : 0 < a ∨ 0 < x) (hn : a < n) (hk : 0 < K) (hq : 0 ≤ q)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < op n a K q (barrier n K) x := by
  have b : deriv (barrier n K) = fun t => 2*t-1 := by
    funext t
    unfold barrier
    convert (((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).const_sub
      (1+2*(n+1)/K)).deriv using 1
    ring
  have d : deriv (fun t : ℝ => 2*t-1) x = 2 := by
    simpa using (((hasDerivAt_id' x).const_mul 2).sub_const 1).deriv
  unfold op
  rw [b,d]
  have w : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have l : 0 < a*(1-x)+(n-a)*x := by
    rcases hx.1.eq_or_lt with h|h
    · have ap : 0 < a := pos.resolve_right (not_lt.mpr h.ge)
      rw [← h]; simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr hx.2))
      (mul_pos (sub_pos.mpr hn) h)
  have j := mul_nonneg hq (barrier_pos (ha.trans_lt hn) hk x).le
  have e : K*(2*(n+1)/K) = 2*(n+1) := by field_simp
  have p := mul_nonneg (mul_nonneg hk.le w) (show 0 ≤ 1-x*(1-x) by nlinarith [sq_nonneg (2*x-1)])
  unfold barrier at *
  nlinarith only [l,p,w,j,congrArg (fun t => t*(x*(1-x))) e]

lemma op_add (c : ContDiff ℝ 2 u) {v : ℝ → ℝ} (b : ContDiff ℝ 2 v) (r : ℝ) :
    op n a K q (fun t => u t+r*v t) x = op n a K q u x + r*op n a K q v x := by
  have add (f g : ℝ → ℝ) (df : Differentiable ℝ f) (dg : Differentiable ℝ g) :
      deriv (fun t => f t+r*g t) = fun t => deriv f t+r*deriv g t :=
    funext fun t => ((df t).hasDerivAt.add ((dg t).hasDerivAt.const_mul r)).deriv
  unfold op
  rw [add _ _ (c.differentiable (by norm_num)) (b.differentiable (by norm_num)),
    add _ _ ((c.deriv' (n:=1)).differentiable (by norm_num)) ((b.deriv' (n:=1)).differentiable (by norm_num))]
  ring

lemma nonneg (ha : 0 < a) (hn : a < n) (hk : 0 < K) (hq : 0 ≤ q)
    (c : ContDiff ℝ 2 u) (eq : ∀ t ∈ Icc (0:ℝ) 1, op n a K q u t = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ u x := by
  by_contra! h
  have b : ContDiff ℝ 2 (barrier n K) := by unfold barrier; fun_prop
  have p := barrier_pos (ha.trans hn) hk
  obtain ⟨r,hr,l,t,ht,e⟩ := exists_contact_point isCompact_Icc c.continuous b.continuous
    (fun y _ => (p y).le) (fun y _ => Or.inr (p y)) hx h
  have m : IsMinOn (fun y => u y+r*barrier n K y) (Icc 0 1) t := by
    intro y hy
    exact e.le.trans (l y hy)
  have f := at_min (q:=q) (K:=K) ha.le hn ht m (c.add (contDiff_const.mul b)) e
  rw [op_add c b,eq t ht,zero_add] at f
  exact (mul_pos hr (barrier_strict ha.le (.inl ha) hn hk hq ht)).not_ge f

theorem unique (ha : 0 < a) (hn : a < n) (hk : 0 < K) (hq : 0 ≤ q)
    (c : ContDiff ℝ 2 u) (eq : ∀ t ∈ Icc (0:ℝ) 1, op n a K q u t = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : u x = 0 := by
  have l := nonneg ha hn hk hq c eq hx
  have e : ∀ t ∈ Icc (0:ℝ) 1, op n a K q (fun y => 0+(-1)*u y) t = 0 := by
    intro t ht
    rw [op_add contDiff_const c, eq t ht]
    simp [op]
  have r := nonneg ha hn hk hq (contDiff_const.add (contDiff_const.mul c)) e hx
  linarith
end Spectral.Gap
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.Gap
variable {d : ℕ} {f : unitSphere d → ℝ}
def w (k t : ℝ) (x : unitSphere d) := Real.exp ((1/2-t)*k*height x)
def exponentialMoment (k : ℝ) (f : unitSphere d → ℝ) (t : ℝ) := ∫ x, w k t x * f x ∂sigma d
def dz (k : ℝ) (f : unitSphere d → ℝ) (x : unitSphere d) := -k*height x*f x

lemma wc (k t : ℝ) : Continuous (w (d:=d) k t) := weight_cont d _
lemma dz_int (k : ℝ) (h : Integrable f (sigma d)) : Integrable (dz k f) (sigma d) :=
  integrable_mul_continuous h (by unfold height; fun_prop)

lemma moment_deriv (k t : ℝ) (h : Integrable f (sigma d)) :
    HasDerivAt (exponentialMoment k f) (exponentialMoment k (dz k f) t) t := by
  let F := fun s x => w k s x*f x
  let D := fun s x => w k s x*dz k f x
  have c : Continuous (fun p : ℝ × unitSphere d => w k p.1 p.2) := by unfold w height; fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X:=unitSphere d))).exists_bound_of_continuousOn
    c.continuousOn
  have i (s) : Integrable (F s) (sigma d) := integrable_mul_continuous h (wc k s)
  have j := dz_int k h
  have b (x : unitSphere d) (s : ℝ) (hs : s ∈ Metric.closedBall t 1) :
      ‖D s x‖ ≤ B*‖dz k f x‖ := by
    unfold D
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (s,x) ⟨hs,trivial⟩) (norm_nonneg _)
  have e (x : unitSphere d) (s : ℝ) : HasDerivAt (fun r => F r x) (D s x) s := by
    have u := (((((hasDerivAt_id' s).const_sub (1/2 : ℝ)).mul_const k).mul_const (height x)).exp).mul_const (f x)
    exact u.congr_deriv (by unfold D w dz; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (Metric.closedBall_mem_nhds t (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun s => (i s).aestronglyMeasurable) (i t)
    (integrable_mul_continuous j (wc k t)).aestronglyMeasurable (ae_of_all _ b) (j.norm.const_mul B)
    (ae_of_all _ fun x s _ => e x s)).2

lemma moment_derivative (k : ℝ) (h : Integrable f (sigma d)) :
    deriv (exponentialMoment k f) = exponentialMoment k (dz k f) := funext fun t => (moment_deriv k t h).deriv

lemma moment_continuous (k : ℝ) (h : Integrable f (sigma d)) : ContDiff ℝ 2 (exponentialMoment k f) := by
  have c {g : unitSphere d → ℝ} (i : Integrable g (sigma d)) : Differentiable ℝ (exponentialMoment k g) :=
    fun t => (moment_deriv k t i).differentiableAt
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv, moment_derivative k h]
  refine ⟨c h,by simp,?_⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiff_succ_iff_deriv, moment_derivative k (dz_int k h)]
  exact ⟨c (dz_int k h),by simp,contDiff_zero.mpr (c (dz_int k (dz_int k h))).continuous⟩
end Spectral.Gap
end

section
open Set Filter Topology MeasureTheory

namespace Spectral.Gap
variable {d K r : ℝ} {u : ℝ → ℝ}
lemma zero_nonneg (hd : 0 < d) (hk : 0 < K) (c : ContDiff ℝ 2 u)
    (e : u 0 = 0) (eq : ∀ t, op d 0 K 0 u t = 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ u x := by
  by_contra! h
  have b : ContDiff ℝ 2 (barrier d K) := by unfold barrier; fun_prop
  have p := barrier_pos hd hk
  obtain ⟨s,hs,l,t,ht,j⟩ := exists_contact_point isCompact_Icc c.continuous b.continuous
    (fun y _ => (p y).le) (fun y _ => Or.inr (p y)) hx h
  have m : IsMinOn (fun y => u y+s*barrier d K y) (Icc 0 1) t := by
    intro y hy
    exact j.le.trans (l y hy)
  have f : 0 < t := ht.1.lt_of_ne (by
    intro a; subst t; rw [e,zero_add] at j; exact (mul_pos hs (p _)).ne' j)
  have height := at_min (q:=0) (K:=K) le_rfl hd ht m (c.add (contDiff_const.mul b)) j
  rw [op_add c b,eq,zero_add] at height
  exact (mul_pos hs (barrier_strict le_rfl (.inr f) hd hk le_rfl ht)).not_ge height

lemma axial_factor (hd : 0 < d) (hk : 0 < K) (hr : r ≤ d)
    {v : ℝ → ℝ} (cv : ContDiff ℝ 2 v) (eq : ∀ t, op d 0 K (-r) (fun y => y*v y) t = 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : v x = 0 := by
  have dv := cv.differentiable (by norm_num)
  have dd := (cv.deriv' (n:=1)).differentiable one_ne_zero
  have e : deriv (fun y => y*v y) = fun y => v y+y*deriv v y := by
    funext y
    simpa using ((hasDerivAt_id' y).mul (dv y).hasDerivAt).deriv
  let F := op (d+2) 2 K (d-r) v
  have b (t : ℝ) (ht : t ≠ 0) : F t = 0 := by
    have j := eq t
    unfold op at j
    have e2 : deriv (fun y => v y+y*deriv v y) t =
        deriv v t+(1*deriv v t+t*deriv (deriv v) t) :=
      ((dv t).hasDerivAt.add ((hasDerivAt_id' t).mul (dd t).hasDerivAt)).deriv
    rw [e,e2] at j
    apply (mul_eq_zero.mp (show t*F t = 0 by unfold F op; linear_combination j)).resolve_left ht
  have c1 := dv.continuous
  have c2 := dd.continuous
  have c3 := (cv.deriv' (n:=1)).continuous_deriv le_rfl
  have c : Continuous F := by unfold F op; fun_prop
  refine unique (by norm_num : (0:ℝ)<2) (by linarith : 2<d+2) hk (sub_nonneg.mpr hr) cv ?_ hx
  intro t _
  change F t = 0
  by_cases h : t = 0
  · subst t
    exact tendsto_nhds_unique ((c.tendsto 0).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (show (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝[≠] 0] F from
        by filter_upwards [self_mem_nhdsWithin] with y hy using (b y hy).symm))
  exact b t h

theorem axial {m : ℕ} {f : unitSphere m → ℝ} {k : ℝ} (h : Integrable f (sigma m))
    (hd : 0 < d) (hk : k ≠ 0) (hr : r ≤ d) (e : exponentialMoment k f 0 = 0)
    (eq : ∀ t, op d 0 (k^2) (-r) (exponentialMoment k f) t = 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : exponentialMoment k f x = 0 := by
  have c := moment_continuous k h
  have p := sq_pos_of_ne_zero hk
  by_cases a : r = 0
  · subst r
    simp only [neg_zero] at eq
    have b : ∀ t, op d 0 (k^2) 0 (fun y => 0+(-1)*exponentialMoment k f y) t = 0 := by
      intro t
      rw [op_add contDiff_const c, eq]
      simp [op]
    have l := zero_nonneg hd p c e eq hx
    have u := zero_nonneg hd p (contDiff_const.add (contDiff_const.mul c)) (by simp [e]) b hx
    linarith
  let v := fun t => (-(1-t)*deriv (deriv (exponentialMoment k f)) t+d*deriv (exponentialMoment k f) t+
    k^2*(1-t)*exponentialMoment k f t)/r
  have b : exponentialMoment k f = fun y => y*v y := by
    funext t
    have j := eq t
    unfold op at j
    unfold v
    rw [← mul_div_assoc,eq_div_iff a]
    linear_combination -j
  have c1 : ContDiff ℝ 2 (deriv (exponentialMoment k f)) := by rw [moment_derivative k h]; exact moment_continuous _ (dz_int k h)
  have c2 : ContDiff ℝ 2 (deriv (deriv (exponentialMoment k f))) := by
    rw [moment_derivative k h, moment_derivative k (dz_int k h)]
    exact moment_continuous _ (dz_int _ (dz_int k h))
  have cv : ContDiff ℝ 2 v := by unfold v; fun_prop
  rw [b] at eq ⊢
  change x*v x = 0
  rw [axial_factor hd p hr cv eq hx,mul_zero]
end Spectral.Gap
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.Gap
variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
def quadraticPotential (d : ℕ) (k height : ℝ) := k^2/4*(1-height^2)-d*k/2*height

def eigenEquation (k r : ℝ) (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) : Prop :=
  ∀ φ : ambientSpace d → ℝ, ContDiff ℝ ∞ φ →
  (∫ x, ⟪G x,tangentGradient φ x⟫ ∂sigma d) =
    ∫ x, f x*((r - quadraticPotential d k (height x))*φ x.val) ∂sigma d

def probe (a : unitSphere d) (s : ℝ) (l : ℕ) (y : ambientSpace d) := exponentialMode 1 s y * cap a y ^ l
lemma smooth (a : unitSphere d) (s : ℝ) (l : ℕ) : ContDiff ℝ ∞ (probe a s l) := by
  unfold probe cap
  exact (cont_diff_wave _ _).mul (((contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).div_const _).pow _)

lemma grad_probe (a : unitSphere d) (s : ℝ) (l : ℕ) (x : unitSphere d) (u : ambientSpace d) :
    ⟪tangentGradient (probe a s l) x,u⟫ =
    s*probe a s l x.val*(⟪(pole d).val,u⟫-height x*⟪x.val,u⟫) +
    l/2*probe a s (l-1) x.val*(⟪a.val,u⟫-⟪x.val,a.val⟫*⟪x.val,u⟫) := by
  have b : ContDiff ℝ ∞ (fun y => cap a y ^ l) := by
    unfold cap
    exact ((contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).div_const _).pow _
  unfold probe
  rw [grad_product (cont_diff_wave 1 s) b,cap_grad,wave_grad,real_inner_smul_left,
      inner_sub_left,real_inner_smul_left]
  ring

def ib (φ : ambientSpace d → ℝ) (u : ambientSpace d) (x : unitSphere d) :=
  d*φ x.val*⟪x.val,u⟫-⟪tangentGradient φ x,u⟫

lemma probe_test {k r : ℝ} (h : isWeakGradient f G) (e : eigenEquation k r f G) (a : unitSphere d) (s : ℝ) (l : ℕ) :
    (∫ x, f x * (s * ib (probe a s l) (pole d).val x +
      l/2 * ib (probe a s (l-1)) a.val x - (r - quadraticPotential d k (height x))*probe a s l x.val) ∂sigma d) = 0 := by
  have c := smooth a s l
  have b := smooth a s (l-1)
  have i {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) (u : ambientSpace d) :
      Integrable (fun x => f x * ib φ u x) (sigma d) := by
    have q := continuous_tangent_gradient p
    have t := p.continuous
    exact h.1.integrable_mul (test_lp (by unfold ib; fun_prop))
  have j {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) (u : ambientSpace d) :
      Integrable (fun x : unitSphere d => φ x.val * ⟪G x,u⟫) (sigma d) :=
    (test_lp (p.continuous.comp continuous_subtype_val)).integrable_mul (h.2.1.inner_const u)
  have m : Integrable (fun x => f x*((r-quadraticPotential d k (height x))*probe a s l x.val)) (sigma d) := by
    have t := c.continuous
    exact h.1.integrable_mul (test_lp (by unfold quadraticPotential height; fun_prop))
  simp_rw [mul_sub (f _),mul_add (f _),mul_left_comm (f _) s,mul_left_comm (f _) ((l:ℝ)/2)]
  rw [integral_sub (show Integrable (fun x => s * (f x * ib (probe a s l) (pole d).val x) + (l:ℝ)/2 * (f x * ib (probe a s (l-1)) a.val x)) (sigma d) from ((i c _).const_mul s).add ((i b _).const_mul _)) m,
    integral_add ((i c _).const_mul s) ((i b _).const_mul _),integral_const_mul,
    integral_const_mul,← e _ c,sub_eq_zero]
  unfold ib
  rw [← h.2.2.2 _ _ c,← h.2.2.2 _ _ b,← integral_const_mul,← integral_const_mul,
    ← integral_add ((j c _).const_mul _) ((j b _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [h.2.2.1] with x hx
  rw [real_inner_comm (tangentGradient _ _) (G x),grad_probe,real_inner_comm (G x) x.val,hx,
    real_inner_comm (G x) (pole d).val,real_inner_comm (G x) a.val]
  ring

lemma ib_a (a : unitSphere d) (s : ℝ) (n : ℕ) (x : unitSphere d) :
    ib (probe a s n) a.val x = probe a s n x.val *
      (d*⟪x.val,a.val⟫-s*(⟪(pole d).val,a.val⟫-height x*⟪x.val,a.val⟫)
        -n*(1-⟪x.val,a.val⟫)) := by
  unfold ib
  rw [grad_probe,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp a.property]
  cases n with
  | zero => simp [probe]; ring
  | succ n =>
    simp only [probe,Nat.succ_sub_one,Nat.cast_succ,pow_succ,cap]
    ring

def coeff (d : ℕ) (l k r t height : ℝ) :=
  -(t*(1-t))*(-k*height)*(-k*height)+(((d:ℝ)+2*l)*t-l)*(-k*height) +
    (k^2*(t*(1-t))+(l*(l+d-1)-r))

set_option maxHeartbeats 1500000 in
lemma expand (a : unitSphere d) (k r t : ℝ) (l : ℕ) (x : unitSphere d) :
    let s := (1/2-t)*k
    s * ib (probe a s l) (pole d).val x +
      l/2 * ib (probe a s (l-1)) a.val x - (r - quadraticPotential d k (height x))*probe a s l x.val =
    coeff d l k r t (height x) * probe a s l x.val -
    l*((l-1:ℝ)+d/2+s*(⟪(pole d).val,a.val⟫+height x))*probe a s (l-1) x.val := by
  dsimp only
  rw [ib_a]
  unfold ib
  rw [grad_probe,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (pole d).property,
    real_inner_comm a.val (pole d).val,real_inner_comm (pole d).val x.val,
    show ⟪(pole d).val,x.val⟫ = height x from pole_height x]
  cases l with
  | zero => simp only [Nat.cast_zero,zero_mul,zero_div,coeff,quadraticPotential]; ring
  | succ n =>
    simp only [probe,Nat.succ_sub_one,Nat.cast_succ,pow_succ,cap,coeff,quadraticPotential]
    ring
end Spectral.Gap
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.Gap
variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d} {k r : ℝ}

def slice (a : unitSphere d) (f : unitSphere d → ℝ) (l : ℕ) (x : unitSphere d) := f x * cap a x.val ^ l

lemma main_integral (a : unitSphere d) (h : Integrable f (sigma d)) (k r t : ℝ) (l : ℕ) :
    op (d+2*(l:ℝ)) l (k^2) (l*((l:ℝ)+d-1)-r) (exponentialMoment k (slice a f l)) t =
    ∫ x, f x * (coeff d l k r t (height x) * probe a ((1/2-t)*k) l x.val) ∂sigma d := by
  have i : Integrable (slice a f l) (sigma d) := moment_int a h l
  have j := dz_int k i
  have b := wc (d:=d) k t
  unfold op
  rw [moment_derivative k i,moment_derivative k j]
  unfold exponentialMoment
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable_mul_continuous (dz_int k j) b).const_mul _) ((integrable_mul_continuous j b).const_mul _),
    ← integral_add (show Integrable (fun x => -(t*(1-t))*(w k t x*dz k (dz k (slice a f l)) x) +
      ((d+2*(l:ℝ))*t-l)*(w k t x*dz k (slice a f l) x)) (sigma d) from
        ((integrable_mul_continuous (dz_int k j) b).const_mul _).add ((integrable_mul_continuous j b).const_mul _))
      ((integrable_mul_continuous i b).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [coeff,probe,slice,dz,w,exponentialMode,height]
  ring

lemma lower_integral (a : unitSphere d) (h : Integrable f (sigma d))
    (l : ℕ) (zero : ∀ t ∈ Icc (0:ℝ) 1, exponentialMoment k (slice a f (l-1)) t = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, f x * (l*((l-1:ℝ)+d/2+(1/2-t)*k*(⟪(pole d).val,a.val⟫+height x)) *
      probe a ((1/2-t)*k) (l-1) x.val) ∂sigma d) = 0 := by
  have i : Integrable (slice a f (l-1)) (sigma d) := moment_int a h _
  have j := moment_deriv k t i
  have v : exponentialMoment k (dz k (slice a f (l-1))) t = 0 := by
    have e : EqOn (exponentialMoment k (slice a f (l-1))) (fun _ => 0) (Icc 0 1) := zero
    have u := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) _ ht
    exact (j.hasDerivWithinAt.derivWithin u).symm.trans (
      ((hasDerivWithinAt_const t (Icc 0 1) (0:ℝ)).congr e (zero _ ht)).derivWithin u)
  let A := l*((l-1:ℝ)+d/2+(1/2-t)*k*⟪(pole d).val,a.val⟫)
  let B := -(l:ℝ)*(1/2-t)
  trans A*exponentialMoment k (slice a f (l-1)) t + B*exponentialMoment k (dz k (slice a f (l-1))) t
  swap; · rw [v,zero _ ht]; ring
  unfold exponentialMoment
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable_mul_continuous i (wc k t)).const_mul _) ((integrable_mul_continuous (dz_int k i) (wc k t)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [A,B,probe,exponentialMode,height,slice,w,dz]
  ring

lemma recursion (a : unitSphere d) (h : isWeakGradient f G) (e : eigenEquation k r f G) (l : ℕ) (t : ℝ) :
    op (d+2*(l:ℝ)) l (k^2) (l*((l:ℝ)+d-1)-r) (exponentialMoment k (slice a f l)) t =
    ∫ x, f x * (l*((l-1:ℝ)+d/2+(1/2-t)*k*(⟪(pole d).val,a.val⟫+height x)) *
      probe a ((1/2-t)*k) (l-1) x.val) ∂sigma d := by
  have i := h.1.integrable (by norm_num)
  rw [main_integral a i,← sub_eq_zero]
  have c (m : ℕ) : Continuous (fun x : unitSphere d => probe a ((1/2-t)*k) m x.val) :=
    (smooth _ _ _).continuous.comp continuous_subtype_val
  have b {g : unitSphere d → ℝ} (p : Continuous g) :
      Integrable (fun x => f x * g x) (sigma d) := h.1.integrable_mul (test_lp p)
  rw [← integral_sub (b (Continuous.mul (by unfold coeff height; fun_prop) (c l)))
    (b (Continuous.mul (by unfold height; fun_prop) (c (l-1))))]
  refine Eq.trans (integral_congr_ae ?_) (probe_test h e a ((1/2-t)*k) l)
  filter_upwards with x
  rw [← mul_sub]
  exact congrArg (f x * ·) (expand a k r t l x).symm

lemma vanishing (hd : 0 < d) (hk : k ≠ 0) (hr : r ≤ d) (h : isWeakGradient f G)
    (e : eigenEquation k r f G) (m : exponentialMoment k f 0 = 0) (a : unitSphere d) (l : ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, exponentialMoment k (slice a f l) t = 0 := by
  have i := h.1.integrable (by norm_num)
  induction l with
  | zero =>
    have b : slice a f 0 = f := by funext x; simp [slice]
    rw [b]
    intro t ht
    apply axial i (by exact_mod_cast hd) hk hr m _ ht
    intro y
    simpa [b] using recursion a h e 0 y
  | succ n ih =>
    have p : 0 < (n.succ:ℝ) := by positivity
    have q : 0 ≤ (n.succ:ℝ)*(n.succ+d-1:ℝ)-r := by
      push_cast
      nlinarith [show 0 ≤ (n:ℝ)*d by positivity]
    intro t ht
    refine unique p (by linarith : (n.succ:ℝ) < d+2*(n.succ:ℝ))
      (sq_pos_of_ne_zero hk) q (moment_continuous k (f:=slice a f _) (moment_int a i _)) ?_ ht
    intro y hy
    exact (recursion a h e n.succ y).trans (lower_integral a i n.succ ih hy)

theorem no_eigen (hd : 0 < d) (hk : k ≠ 0) (hr : r ≤ d) (h : isWeakGradient f G)
    (e : eigenEquation k r f G) (m : exponentialMoment k f 0 = 0) : f =ᵐ[sigma d] 0 := by
  have v (l : ℕ) : capAverage f l = (fun _ => 0) := by
    funext a
    have j := vanishing hd hk hr h e m a l (1/2) (by constructor <;> norm_num)
    simp [exponentialMoment,w,slice] at j
    simp [capAverage,moment,j]
  apply avg_identify hd (h.1.integrable (by norm_num)) (continuous_const (y:=(0:ℝ)))
  rw [funext v]
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  exact Eventually.of_forall fun _ _ => by simpa
end Spectral.Gap
end

end TiltedSphere
