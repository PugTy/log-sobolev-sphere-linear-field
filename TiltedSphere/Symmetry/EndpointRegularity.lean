import TiltedSphere.Symmetry.EquatorialAsymmetry

/-! Compute the latitude equation and recover derivatives at the poles from its flux. Orient the axis and construct the smooth ordered logarithmic profile. -/

noncomputable section
namespace TiltedSphere

section
open Set Filter Topology

abbrev profileInterval := Icc (-1:ℝ) 1
abbrev profileInterior := Ioo (-1:ℝ) 1
def profileWeight (x : ℝ) := 1-x^2
def fluxWeight (D x : ℝ) := profileWeight x ^ (D/2)
abbrev edge (a : ℝ) := 𝓝[profileInterval \ {a}] a
def isEndpoint (a : ℝ) := a = -1 ∨ a = 1

lemma profile_weight_pos {x : ℝ} (h : x ∈ profileInterior) : 0 < profileWeight x := by
  unfold profileWeight
  nlinarith [h.1,h.2]

lemma eventually_interior {a : ℝ} (h : isEndpoint a) : ∀ᶠ x in edge a, x ∈ profileInterior ∧ x ≠ 0 := by
  have n : a ≠ 0 := by rcases h with rfl|rfl <;> norm_num
  have l : ∀ᶠ x in 𝓝 a, x ≠ 0 := continuousAt_id.eventually_ne n
  have r : ∀ᶠ x in 𝓝 a, a-1 < x ∧ x < a+1 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  unfold edge
  filter_upwards [self_mem_nhdsWithin,l.filter_mono nhdsWithin_le_nhds,
    r.filter_mono nhdsWithin_le_nhds] with x hx nx i
  have j : x ≠ a := hx.2
  refine ⟨?_,nx⟩
  rcases h with rfl|rfl
  · exact ⟨lt_of_le_of_ne hx.1.1 j.symm,by linarith [i.2]⟩
  exact ⟨by linarith [i.1],lt_of_le_of_ne hx.1.2 j⟩

lemma flux_weight_tendsto_zero {a D : ℝ} (h : isEndpoint a) (p : 0 < D) : Tendsto (fluxWeight D) (edge a) (𝓝 0) := by
  have c : Continuous (fluxWeight D) := (Real.continuous_rpow_const (by positivity : 0 ≤ D/2)).comp
    (show Continuous profileWeight by unfold profileWeight; fun_prop)
  have e : fluxWeight D a = 0 := by
    rcases h with rfl|rfl <;> norm_num [fluxWeight,profileWeight,Real.zero_rpow (by positivity : D/2 ≠ 0)]
  exact e ▸ (c.tendsto a).mono_left (show edge a ≤ 𝓝 a from nhdsWithin_le_nhds)

lemma has_deriv_at_flux_weight (D : ℝ) {x : ℝ} (h : x ∈ profileInterior) :
    HasDerivAt (fluxWeight D) (-D*x*profileWeight x^(D/2-1)) x := by
  have t : HasDerivAt profileWeight (-2*x) x :=
    (((hasDerivAt_id' x).pow 2).const_sub 1).congr_deriv (by norm_num)
  exact (t.rpow_const (p:=D/2) (Or.inl (profile_weight_pos h).ne')).congr_deriv (by ring)

structure ProfileEquation (D : ℝ) (f F : ℝ → ℝ) : Prop where
  pos : 0 < D
  cont : ContinuousOn f profileInterval
  d1 : ∀ x ∈ profileInterior, DifferentiableAt ℝ f x
  d2 : ∀ x ∈ profileInterior, DifferentiableAt ℝ (deriv f) x
  ode : ∀ x ∈ profileInterior, profileWeight x * deriv (deriv f) x - D*x*deriv f x = F x
  flux : ∀ a, isEndpoint a → Tendsto (fun x => fluxWeight D x * deriv f x) (edge a) (𝓝 0)

variable {D a : ℝ} {f F : ℝ → ℝ}

lemma ProfileEquation.product (h : ProfileEquation D f F) {x : ℝ} (hx : x ∈ profileInterior) :
    HasDerivAt (fun t => fluxWeight D t * deriv f t) (F x * profileWeight x^(D/2-1)) x := by
  apply ((has_deriv_at_flux_weight D hx).mul (h.d2 x hx).hasDerivAt).congr_deriv
  unfold fluxWeight
  rw [← h.ode x hx,Real.rpow_sub_one (profile_weight_pos hx).ne']
  have := profile_weight_pos hx
  field_simp
  ring

lemma end_mem (h : isEndpoint a) : a ∈ profileInterval := by rcases h with rfl|rfl <;> norm_num [profileInterval]

lemma ProfileEquation.limit (h : ProfileEquation D f F) (c : ContinuousOn F profileInterval) (e : isEndpoint a) :
    Tendsto (deriv f) (edge a) (𝓝 (F a / (-D*a))) := by
  have P := h.pos
  have z : a ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  have t := HasDerivWithinAt.lhopital_zero_nhdsWithin_convex
    (f:=fun x => fluxWeight D x * deriv f x) (g:=fluxWeight D) (a:=a) (s:=profileInterval)
    (f':=fun x => F x * profileWeight x^(D/2-1)) (g':=fun x => -D*x*profileWeight x^(D/2-1))
    (l:=𝓝 (F a / (-D*a))) (convex_Icc _ _)
    ((eventually_interior e).mono fun x hx => (h.product hx.1).hasDerivWithinAt)
    ((eventually_interior e).mono fun x hx => (has_deriv_at_flux_weight D hx.1).hasDerivWithinAt)
    ((eventually_interior e).mono fun x hx => mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr P.ne') hx.2)
      (Real.rpow_pos_of_pos (profile_weight_pos hx.1) _).ne')
    (h.flux a e) (flux_weight_tendsto_zero e P) (by
      have j := (continuousWithinAt_diff_self.mpr (c a (end_mem e))).tendsto.div
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
        (mul_ne_zero (neg_ne_zero.mpr P.ne') z)
      refine j.congr' ?_
      filter_upwards [eventually_interior e] with x hx
      exact (mul_div_mul_right _ _ (Real.rpow_pos_of_pos (profile_weight_pos hx.1) (D/2-1)).ne').symm)
  refine t.congr' ?_
  filter_upwards [eventually_interior e] with x hx
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (profile_weight_pos hx.1) _).ne'

lemma has_deriv_within_at_endpoint {L : ℝ} (e : isEndpoint a) (c : ContinuousOn f profileInterval)
    (d : ∀ x ∈ profileInterior, DifferentiableAt ℝ f x)
    (t : Tendsto (deriv f) (edge a) (𝓝 L)) :
    HasDerivWithinAt f L profileInterval a ∧ ContinuousWithinAt (derivWithin f profileInterval) profileInterval a := by
  have j := (continuousWithinAt_diff_self.mpr (c a (end_mem e))).tendsto
  have b : HasDerivWithinAt f L profileInterval a := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [show slope f a = fun x => (f x-f a)/(x-a) from funext (slope_def_field f a)]
    apply HasDerivWithinAt.lhopital_zero_nhdsWithin_convex (f':=deriv f)
      (g':=fun _ => 1) (convex_Icc _ _)
    · exact (eventually_interior e).mono fun x hx => ((d x hx.1).hasDerivAt.sub_const _).hasDerivWithinAt
    · exact Eventually.of_forall fun x => ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt
    · exact Eventually.of_forall fun _ => one_ne_zero
    · simpa using j.sub_const (f a)
    · simpa using (tendsto_id (α:=ℝ) (x:=𝓝 a) |>.sub_const a).mono_left
        (show edge a ≤ 𝓝 a from nhdsWithin_le_nhds)
    · simpa using t
  refine ⟨b,continuousWithinAt_diff_self.mp ?_⟩
  rw [ContinuousWithinAt,b.derivWithin (uniqueDiffOn_Icc (by norm_num) a (end_mem e))]
  refine t.congr' ?_
  filter_upwards [eventually_interior e] with x hx
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1.1 hx.1.2)).symm

lemma within_eq {x : ℝ} (hx : x ∈ profileInterior) :
    derivWithin f profileInterval =ᶠ[𝓝 x] deriv f := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)

lemma ProfileEquation.first (h : ProfileEquation D f F) (c : ContinuousOn F profileInterval) :
    DifferentiableOn ℝ f profileInterval ∧ ContinuousOn (derivWithin f profileInterval) profileInterval := by
  have t (x : ℝ) (hx : x ∈ profileInterval) :
      DifferentiableWithinAt ℝ f profileInterval x ∧ ContinuousWithinAt (derivWithin f profileInterval) profileInterval x := by
    by_cases e : isEndpoint x
    · have a := has_deriv_within_at_endpoint e h.cont h.d1 (h.limit c e)
      exact ⟨a.1.differentiableWithinAt,a.2⟩
    have i : x ∈ profileInterior := ⟨lt_of_le_of_ne hx.1 (fun j => e (.inl j.symm)),
      lt_of_le_of_ne hx.2 (fun j => e (.inr j))⟩
    exact ⟨(h.d1 x i).differentiableWithinAt,
      ((h.d2 x i).continuousAt.congr (within_eq i).symm).continuousWithinAt⟩
  exact ⟨fun x hx => (t x hx).1,fun x hx => (t x hx).2⟩
end

section
open Set Filter Topology
open scoped ContDiff

variable {D : ℝ} {f F : ℝ → ℝ}
lemma ProfileEquation.next_diff (h : ProfileEquation D f F) (c : DifferentiableOn ℝ F profileInterval) {x : ℝ} (hx : x ∈ profileInterior) :
    DifferentiableAt ℝ (deriv (deriv f)) x := by
  have v := c.differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have w : DifferentiableAt ℝ profileWeight x := by unfold profileWeight; fun_prop
  have j := (v.add ((differentiableAt_const D |>.mul differentiableAt_id).mul (h.d2 x hx))).div
    w (profile_weight_pos hx).ne'
  apply j.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply,id_eq]
  apply (eq_div_iff (profile_weight_pos hy).ne').mpr
  linarith [h.ode y hy]

lemma ProfileEquation.next_ode (h : ProfileEquation D f F) (c : DifferentiableOn ℝ F profileInterval) {x : ℝ} (hx : x ∈ profileInterior) :
    profileWeight x * deriv (deriv (derivWithin f profileInterval)) x - (D+2)*x*deriv (derivWithin f profileInterval) x =
      derivWithin F profileInterval x + D*derivWithin f profileInterval x := by
  have w : HasDerivAt profileWeight (-2*x) x :=
    (((hasDerivAt_id' x).pow 2).const_sub 1).congr_deriv (by norm_num)
  have l := ((w.mul (h.next_diff c hx).hasDerivAt).fun_sub
    (((hasDerivAt_id' x).const_mul D).mul (h.d2 x hx).hasDerivAt))
  have j := (l.congr_of_eventuallyEq (f₁:=F) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h.ode y hy).symm)).deriv
  have a := within_eq (f:=f) hx
  rw [a.deriv.deriv_eq,a.deriv_eq,a.eq_of_nhds,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),j]
  ring

lemma ProfileEquation.shift (h : ProfileEquation D f F) (c : DifferentiableOn ℝ F profileInterval) :
    ProfileEquation (D+2) (derivWithin f profileInterval) (fun x => derivWithin F profileInterval x + D*derivWithin f profileInterval x) := by
  have a := h.first c.continuousOn
  refine ⟨by linarith [h.pos],a.2,?_,?_,fun _ hx => h.next_ode c hx,?_⟩
  · intro x hx
    exact (h.d2 x hx).congr_of_eventuallyEq (within_eq hx)
  · intro x hx
    exact (h.next_diff c hx).congr_of_eventuallyEq (within_eq hx).deriv
  intro b e
  have t := (c.continuousOn b (end_mem e)).add
    (((continuousWithinAt_const (b:=D)).mul continuousWithinAt_id).mul (a.2 b (end_mem e)))
    (f:=F)
  have j := (flux_weight_tendsto_zero e h.pos).mul (continuousWithinAt_diff_self.mpr t).tendsto
  rw [zero_mul] at j
  refine j.congr' ?_
  filter_upwards [eventually_interior e] with x hx
  have r := within_eq (f:=f) hx.1
  simp only [id_eq,r.deriv_eq,r.eq_of_nhds,fluxWeight]
  rw [show (D+2)/2 = D/2+1 by ring,Real.rpow_add_one (profile_weight_pos hx.1).ne',← h.ode x hx.1]
  ring

lemma unique_diff_profile : UniqueDiffOn ℝ profileInterval := uniqueDiffOn_Icc (by norm_num)

theorem profile_regularity_succ (n : ℕ) (h : ProfileEquation D f F) (c : ContDiffOn ℝ n F profileInterval) :
    ContDiffOn ℝ (n+1 : ℕ) f profileInterval := by
  induction n generalizing D f F with
  | zero =>
    rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin unique_diff_profile]
    have a := h.first c.continuousOn
    exact ⟨a.1,by simp,by simpa using a.2⟩
  | succ n ih =>
    have v := ih h (c.of_le (by simp))
    have w := (contDiffOn_succ_iff_derivWithin unique_diff_profile).mp
      (show ContDiffOn ℝ ((n:WithTop ℕ∞)+1) f profileInterval by simpa using v)
    have l := (contDiffOn_succ_iff_derivWithin unique_diff_profile).mp
      (show ContDiffOn ℝ ((n:WithTop ℕ∞)+1) F profileInterval by simpa using c)
    have j := ih (h.shift l.1) (l.2.2.add (contDiffOn_const.mul w.2.2))
    rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin unique_diff_profile]
    exact ⟨w.1,by simp,j⟩

def forcing (D k c : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(D*f x*Real.log (f x)+(c+k^2*x^2/4)*f x)

theorem smooth_profile {k c : ℝ} (h : ProfileEquation D f (forcing D k c f)) (p : ∀ x ∈ profileInterval, 0 < f x) :
    ContDiffOn ℝ ∞ f profileInterval := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using h.cont
  | succ n ih =>
    apply profile_regularity_succ n h
    exact (((contDiffOn_const.mul ih).mul (ih.log fun x hx => (p x hx).ne')).add
      ((show ContDiffOn ℝ n (fun x : ℝ => c+k^2*x^2/4) profileInterval by fun_prop).mul ih)).neg
end

section
open Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma second_product {u v : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) :
    deriv (deriv (fun t => u t*v t)) 0 =
      deriv (deriv u) 0*v 0 + 2*deriv u 0*deriv v 0 + u 0*deriv (deriv v) 0 := by
  have e : deriv (fun t => u t*v t) =ᶠ[𝓝 0]
      fun t => deriv u t*v t+u t*deriv v t := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with t a b
    exact ((a.differentiableAt (by norm_num)).hasDerivAt.mul
      (b.differentiableAt (by norm_num)).hasDerivAt).deriv
  have du := ((hu.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have dv := ((hv.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  rw [e.deriv_eq]
  refine ((du.mul (hv.differentiableAt (by norm_num)).hasDerivAt).add
    ((hu.differentiableAt (by norm_num)).hasDerivAt.mul dv)).deriv.trans ?_
  ring

lemma axis_height_second_deriv (a x : unitSphere d) (i : Fin (d+1)) :
    deriv (deriv (axisHeight a ∘ arc x i)) 0 =
      (3*x.val i^2-1)*axisHeight a x - 2*x.val i*a.val i := by
  let r := fun t => ‖coordinateLine x.val i t‖
  have n : coordinateLine x.val i 0 ≠ 0 := by simpa [coordinateLine] using val_ne_zero x
  have cl : ContDiffAt ℝ 2 (coordinateLine x.val i) 0 := by unfold coordinateLine; fun_prop
  have cr : ContDiffAt ℝ 2 r 0 := cl.norm ℝ n
  have r0 : r 0 = 1 := by simp [r,coordinateLine]
  have sq : (fun t => r t*r t) = fun t => 1 + (2*x.val i)*t + t*t := by
    funext t
    unfold r coordinateLine
    rw [← sq,← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
    simp
    ring
  have ds (t : ℝ) : HasDerivAt (fun t => r t*r t) (2*x.val i+t+t) t := by
    rw [sq]
    convert ((((hasDerivAt_id' t).const_mul (2*x.val i)).const_add 1).add
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t))) using 1
    ring
  have dr := (cr.differentiableAt (by norm_num)).hasDerivAt
  have r1 : deriv r 0 = x.val i := by
    have e := (dr.mul dr).unique (ds 0)
    rw [r0] at e
    linarith
  have r2 : deriv (deriv r) 0 = 1-x.val i^2 := by
    have e := second_product cr cr
    rw [show deriv (fun t => r t*r t) = _ from funext fun t => (ds t).deriv,
       show deriv (fun t => 2*x.val i+t+t) 0 = 1+1 from (((hasDerivAt_id' (0:ℝ)).const_add (2*x.val i)).add (hasDerivAt_id' 0)).deriv,r0,r1] at e
    linarith
  have ch : ContDiffAt ℝ 2 (axisHeight a ∘ arc x i) 0 :=
    contDiffAt_const.inner ℝ (smooth_arc x i)
  have eq : (fun t => r t * (axisHeight a ∘ arc x i) t) =ᶠ[𝓝 0]
      fun t => axisHeight a x + t*a.val i := by
    filter_upwards [arc_eventually_eq_normalization x i,cl.continuousAt.eventually_ne n] with t e h
    simp only [Function.comp_apply,axisHeight,e,normalizeVector,real_inner_smul_right]
    rw [show r t = ‖coordinateLine x.val i t‖ from rfl,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
    simp [coordinateLine,inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
  have e := second_product cr ch
  rw [eq.deriv.deriv_eq,show deriv (fun t => axisHeight a x + t*a.val i) =
    fun _ => 1*a.val i from funext fun t =>
      (((hasDerivAt_id' t).mul_const (a.val i)).const_add (axisHeight a x)).deriv,
    deriv_const,r2,r1,r0,axis_height_deriv,Function.comp_apply,arc_zero] at e
  linarith
end

section
variable {d : ℕ}
theorem height_trace (a x : unitSphere d) :
    secondDerivativeSum arc (axisHeight a) x = -(d:ℝ)*axisHeight a x ∧ derivativeSquareSum arc (axisHeight a) x = 1-axisHeight a x^2 := by
  have sq (y : unitSphere d) : ∑ i, y.val i ^ 2 = 1 := by
    simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq y.val).symm
  have dot : ∑ i, x.val i * a.val i = axisHeight a x := by
    simp [axisHeight,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  constructor
  · unfold secondDerivativeSum
    simp_rw [axis_height_second_deriv,mul_assoc (2:ℝ)]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,sq,← Finset.mul_sum,dot]
    simp
    ring
  · unfold derivativeSquareSum
    simp_rw [axis_height_deriv,show ∀ u v : ℝ, (u-axisHeight a x*v)^2 =
      u^2 - 2*axisHeight a x*(v*u) + axisHeight a x^2*v^2 by intros; ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,sq,← Finset.mul_sum,dot,
      ← Finset.mul_sum,sq]
    ring
end

section
open Filter Topology Set
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem second_comp {f h : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (h 0))
    (hh : ContDiffAt ℝ 2 h 0) :
    deriv (deriv (f ∘ h)) 0 = deriv (deriv f) (h 0) * deriv h 0 ^ 2 +
      deriv f (h 0) * deriv (deriv h) 0 := by
  have eq : deriv (f ∘ h) =ᶠ[𝓝 0] fun t => deriv f (h t)*deriv h t := by
    filter_upwards [hh.eventually (by norm_num),
      hh.continuousAt.eventually (hf.eventually (by norm_num))] with t a b
    exact ((b.differentiableAt (by norm_num)).hasDerivAt.comp t
      (a.differentiableAt (by norm_num)).hasDerivAt).deriv
  have u := ((hf.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have v := ((hh.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  rw [eq.deriv_eq]
  refine (((u.comp 0 (hh.differentiableAt (by norm_num)).hasDerivAt).mul v).deriv).trans ?_
  simp only [Function.comp_apply]
  ring

theorem radial_trace (a x : unitSphere d) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (axisHeight a x)) :
    secondDerivativeSum arc (f ∘ axisHeight a) x =
    (1-axisHeight a x^2)*deriv (deriv f) (axisHeight a x) - (d:ℝ)*axisHeight a x*deriv f (axisHeight a x) := by
  have sm : ContDiff ℝ 2 (fun u : ambientSpace d => ⟪a.val,u⟫) := (innerSL ℝ a.val).contDiff
  have reg : isTwiceDifferentiableAlong arc (axisHeight a) x := reg_ext sm x
  have e (i : Fin (d+1)) :
      deriv (deriv ((f ∘ axisHeight a) ∘ arc x i)) 0 =
      deriv (deriv f) (axisHeight a x) * deriv (axisHeight a ∘ arc x i) 0 ^ 2 +
      deriv f (axisHeight a x) * deriv (deriv (axisHeight a ∘ arc x i)) 0 := by
    simpa only [Function.comp_apply,arc_zero] using
      second_comp (f:=f) (by simpa using hf) (reg i)
  unfold secondDerivativeSum
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change _ * derivativeSquareSum arc (axisHeight a) x + _ * secondDerivativeSum arc (axisHeight a) x = _
  rw [(height_trace a x).1,(height_trace a x).2]
  ring
end

section
variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
theorem axial_equation (b : minimizerRepresentative k v g) (a x : unitSphere d)
    (axis : (k*TiltedSphere.axisHeight a x)^2 = (k*height x)^2)
    {f : ℝ → ℝ} (rep : TiltedSphere.restrictToSphere g = f ∘ TiltedSphere.axisHeight a)
    (hf : ContDiffAt ℝ 2 f (TiltedSphere.axisHeight a x)) :
    let t := TiltedSphere.axisHeight a x;
    -((1-t^2)*deriv (deriv f) t - (d:ℝ)*t*deriv f t) =
       d*f t*Real.log (f t)+(functional k v+k^2*t^2/4)*f t := by
  have e := b.2.2.2.2 x
  rw [← arc_lap,rep,TiltedSphere.radial_trace a x hf,potential] at e
  have eq : g x.val = f (TiltedSphere.axisHeight a x) := congrFun rep x
  rw [eq] at e
  simp only [mul_pow] at axis
  dsimp only
  rw [axis]
  linarith
end

section
open Set
theorem height_range {d : ℕ} (hd : 0 < d) (a : unitSphere d) :
    Icc (-1 : ℝ) 1 ⊆ range (TiltedSphere.axisHeight a) := by
  have rank : 1 < Module.rank ℝ (ambientSpace d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [ambientSpace]; omega)
  letI : PreconnectedSpace (unitSphere d) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank 0 1)
  let b : unitSphere d := ⟨-a.val,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have c : Continuous (TiltedSphere.axisHeight a) := by unfold TiltedSphere.axisHeight; fun_prop
  simpa [b,TiltedSphere.axisHeight] using intermediate_value_univ b a c
end

section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

def fixedSign (v : SobolevPair d) :=
  ∃ s : ℝ, ∀ᵐ x ∂sigma d, v.1 x = s*|v.1 x|

def orderedLog (g : ambientSpace d → ℝ) (k : ℝ) :=
  ∃ (a : unitSphere d) (ε : ℝ) (u : ℝ → ℝ), (ε = 1 ∨ ε = -1) ∧
    (∀ x, k*TiltedSphere.axisHeight a x = ε*(k*height x)) ∧
    ContDiffOn ℝ ∞ u (Icc (-1) 1) ∧
    (0 < k → ∀ t ∈ Ioo (0 : ℝ) 1, u (-t) < u t) ∧
    TiltedSphere.restrictToSphere g = (fun t => Real.exp (u t/2)) ∘ TiltedSphere.axisHeight a

theorem meridian_of_data (hd : 0 < d) (b : minimizerRepresentative k v g) (sg : fixedSign v)
    (ol : orderedLog g k) : meridian k v := by
  obtain ⟨s,nonneg_of_barrier⟩ := sg
  obtain ⟨a,ε,u,o,axis,sm,order,rep⟩ := ol
  refine ⟨u,functional k v,s,ε,fun x => ε*TiltedSphere.axisHeight a x,o,sm,?_,order,?_⟩
  · intro f t ht
    obtain ⟨x,rfl⟩ := height_range hd a (Ioo_subset_Icc_self ht)
    apply axial_equation b a x _ rep
    · have h : ContDiffAt ℝ 2 u (TiltedSphere.axisHeight a x) :=
        (contDiffOn_infty.mp sm 2).contDiffAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
      exact (h.div_const (2:ℝ)).exp
    · rw [axis]
      rcases o with rfl|rfl <;> ring
  · filter_upwards [nonneg_of_barrier,b.2.2.2.1] with x h j
    have bd : |TiltedSphere.axisHeight a x| ≤ 1 := by
      simpa [TiltedSphere.axisHeight] using abs_real_inner_le_norm a.val x.val
    have e : g x.val = Real.exp (u (TiltedSphere.axisHeight a x)/2) := congrFun rep x
    rw [h,j,e]
    rcases o with rfl|rfl <;> simp [bd,axis]
end

section
open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
theorem data_of_mode (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (m : isExponentialMode k v) : fixedSign v ∧ orderedLog g k := by
  obtain ⟨c,s,hs,h⟩ := m
  have cg : Continuous (TiltedSphere.restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  have ce : Continuous (fun x : unitSphere d => |c| * Real.exp (s*height x/2)) := by unfold height; fun_prop
  have rep := (cg.ae_eq_iff_eq ce (μ:=sigma d)).mp (by
    filter_upwards [b.2.2.2.1,h] with x hx j
    rw [TiltedSphere.restrictToSphere,← hx,j,abs_mul,abs_of_pos (Real.exp_pos _)])
  have nz : |c| ≠ 0 := by
    intro e
    have l := congrFun rep (pole d)
    simp only [TiltedSphere.restrictToSphere,e,zero_mul] at l
    exact (p _).ne' l
  constructor
  · refine ⟨c/|c|,?_⟩
    filter_upwards [h] with x hx
    rw [hx,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,div_mul_cancel₀ _ nz]
  · have l : ∃ (a : unitSphere d) (ε : ℝ), (ε=1 ∨ ε= -1) ∧
        (∀ x, k*TiltedSphere.axisHeight a x = ε*(k*height x)) ∧ ∀ x, k*TiltedSphere.axisHeight a x = s*height x := by
      rcases hs with rfl|e
      · exact ⟨pole d,1,Or.inl rfl,by simp [pole_height],by simp [pole_height]⟩
      let a : unitSphere d := ⟨-(pole d).val,mem_sphere_zero_iff_norm.mpr (by simp)⟩
      have j (x : unitSphere d) : TiltedSphere.axisHeight a x = -height x := by
        rw [← pole_height]; simp [a,TiltedSphere.axisHeight]
      exact ⟨a,-1,Or.inr rfl,by simp [j],by simp [j,e]⟩
    obtain ⟨a,ε,o,axis,j⟩ := l
    refine ⟨a,ε,fun t => 2*Real.log |c|+k*t,o,axis,by fun_prop,?_,?_⟩
    · intro hk t ht
      nlinarith [ht.1]
    · rw [rep]
      funext x
      simp only [Function.comp_apply,j]
      rw [show (2*Real.log |c|+s*height x)/2 = Real.log |c|+s*height x/2 by ring,
        Real.exp_add,Real.exp_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm nz))]

theorem coordinate_iff (hd : 0 < d) (hk : 0 ≤ k) :
    coordinateReduction d k ↔ ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g →
      (∀ x : unitSphere d, 0 < g x.val) → latitude g k → fixedSign v ∧ orderedLog g k :=
  ⟨fun h w u m b p l => data_of_mode b p (mode_of_meridian hd hk (h w u m b p l)),
    fun h w u m b p l => (h w u m b p l).elim (meridian_of_data hd b)⟩
end

section
open MeasureTheory Filter Set

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
lemma zero_gradient (hd : 0 < d) {f : unitSphere d → ℝ} (h : isWeakGradient f (fun _ => 0)) :
    ∀ᵐ x ∂sigma d, f x = ∫ y, f y ∂sigma d := by
  have w : weakPoisson f (fun _ => 0) (fun _ => 0) :=
    ⟨h,integrable_zero _ _ _,by intros; simp⟩
  have a (n : ℕ) (x : unitSphere d) : capAverage f n x = ∫ y, f y ∂sigma d := by
    induction n with
    | zero => simp [capAverage,moment,capScale]
    | succ n ih =>
      have t := avg_step hd w n x
      rw [ih,show capAverage (fun _ => 0) (n+1) x = 0 by simp [capAverage,moment]] at t
      simpa using sub_eq_zero.mp (show capAverage f (n+1) x - (∫ y, f y ∂sigma d) = 0 by simpa using t)
  apply avg_identify hd (h.1.integrable (by norm_num)) (continuous_const (y:=∫ y, f y ∂sigma d))
  exact Metric.tendstoUniformly_iff.mpr fun ε p => Eventually.of_forall fun i x => by simpa [a]

theorem fixed_sign (hd : 0 < d) (m : isMinimizer k v) (b : minimizerRepresentative k v g)
    (p : ∀ x : unitSphere d, 0 < g x.val) : fixedSign v := by
  have c : Continuous (TiltedSphere.restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  obtain ⟨x,_,u⟩ := isCompact_univ.exists_isMinOn (show (univ : Set (unitSphere d)).Nonempty from
    ⟨pole d,trivial⟩) c.continuousOn
  let δ := g x.val/2
  have l : 0 < δ := half_pos (p x)
  have hc : isWeakGradient (fun _ : unitSphere d => δ) (fun _ => 0) := by
    have e : tangentGradient (fun _ : ambientSpace d => δ) = fun _ => 0 := by
      funext y
      simp [tangentGradient,gradient]
    rw [← e]
    exact smooth_weak_gradient d _ contDiff_const
  have a := (weak_gradient_modulus hd _ _ (hc.linear m.1.1 1)).half
    (weak_gradient_modulus hd _ _ (hc.linear m.1.1 (-1))) (-1)
  have w : isWeakGradient (fun y => polarity (v.1 y)*δ) (fun _ => 0) := by
    have h : ∀ᵐ y ∂sigma d, |δ| < |v.1 y| := by
      filter_upwards [b.2.2.2.1] with y hy
      rw [hy,abs_of_pos l]
      exact lt_of_lt_of_le (half_lt_self (p x)) (u (mem_univ y))
    apply a.transfer
    · filter_upwards [h] with y hy using (gate_value (Or.inl hy)).1
    filter_upwards [h] with y hy
    rw [(gate_value (Or.inl hy)).2.1,(gate_value (Or.inl hy)).2.2]
    module
  refine ⟨(∫ y, polarity (v.1 y)*δ ∂sigma d)/δ,?_⟩
  filter_upwards [zero_gradient hd w] with y hy
  rw [← hy,mul_div_cancel_right₀ _ l.ne']
  rcases lt_trichotomy (v.1 y) 0 with j|j|j
  · simp [polarity,j,j.not_gt,abs_of_neg j]
  · simp [j]
  simp [polarity,j,abs_of_pos j]
end

section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {a : unitSphere d} {b : ambientSpace d} {g : ambientSpace d → ℝ} {k : ℝ} {v : SobolevPair d}

def meridianPath (a : unitSphere d) (b : ambientSpace d) (t : ℝ) := t • a.val + Real.sqrt (profileWeight t) • b

lemma path_pt (h : ⟪a.val,b⟫ = 0) (n : ‖b‖ = 1) {t : ℝ} (ht : t ∈ profileInterval) :
    ∃ x : unitSphere d, x.val = meridianPath a b t ∧ TiltedSphere.axisHeight a x = t := by
  have w : 0 ≤ profileWeight t := by unfold profileWeight; nlinarith [ht.1,ht.2]
  have e : ‖meridianPath a b t‖^2 = 1 := by
    unfold meridianPath
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,norm_smul,norm_smul,
      n,TiltedSphere.norm_val_eq_one,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      Real.sq_sqrt w]
    unfold profileWeight
    ring
  have r : ‖meridianPath a b t‖ = 1 := by nlinarith [norm_nonneg (meridianPath a b t)]
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr r⟩,rfl,?_⟩
  simp [TiltedSphere.axisHeight,meridianPath,inner_add_right,real_inner_smul_right,h]

lemma continuous_meridian_path (a : unitSphere d) (b : ambientSpace d) : Continuous (meridianPath a b) := by
  unfold meridianPath profileWeight
  fun_prop

lemma cont_diff_at_meridian_path (a : unitSphere d) (b : ambientSpace d) {x : ℝ} (hx : x ∈ profileInterior) :
    ContDiffAt ℝ 2 (meridianPath a b) x := by
  have j : ContDiffAt ℝ 2 profileWeight x := by unfold profileWeight; fun_prop
  exact (contDiffAt_id.smul contDiffAt_const).add ((j.sqrt (profile_weight_pos hx).ne').smul contDiffAt_const)

def pathSpeed (g : ambientSpace d → ℝ) (a : unitSphere d) (b : ambientSpace d) (x : ℝ) :=
  fderiv ℝ g (meridianPath a b x) (Real.sqrt (profileWeight x) • a.val - x • b)

lemma continuous_path_speed (c : ContDiff ℝ 2 g) (a : unitSphere d) (b : ambientSpace d) : Continuous (pathSpeed g a b) := by
  exact ((c.continuous_fderiv (by norm_num)).comp (continuous_meridian_path a b)).clm_apply
    (by unfold profileWeight; fun_prop)

lemma speed_eq (c : ContDiff ℝ 2 g) (a : unitSphere d) (b : ambientSpace d) {x : ℝ} (hx : x ∈ profileInterior) :
    Real.sqrt (profileWeight x)*deriv (g ∘ meridianPath a b) x = pathSpeed g a b x := by
  have w : HasDerivAt profileWeight (-2*x) x :=
    (((hasDerivAt_id' x).pow 2).const_sub 1).congr_deriv (by norm_num)
  have t := ((hasDerivAt_id' x).smul_const a.val).fun_add
    ((w.sqrt (profile_weight_pos hx).ne').smul_const b)
  have j := ((c.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x t).deriv
  change deriv (g ∘ meridianPath a b) x = _ at j
  rw [j,← smul_eq_mul,← map_smul,smul_add,one_smul,smul_smul]
  have p := Real.sqrt_pos.mpr (profile_weight_pos hx)
  rw [show Real.sqrt (profileWeight x)*(-2*x/(2*Real.sqrt (profileWeight x))) = -x by field_simp,neg_smul,← sub_eq_add_neg]
  rfl

lemma profile_flux (hd : 0 < d) (c : ContDiff ℝ 2 g)
    (e : EqOn (g ∘ meridianPath a b) (g ∘ meridianPath a (-b)) profileInterval)
    (u : ℝ) (hu : isEndpoint u) :
    Tendsto (fun x => fluxWeight d x * deriv (g ∘ meridianPath a b) x) (edge u) (𝓝 0) := by
  have w : profileWeight u = 0 := by rcases hu with rfl|rfl <;> norm_num [profileWeight]
  have z : pathSpeed g a b u + pathSpeed g a (-b) u = 0 := by
    simp [pathSpeed,meridianPath,w]
  have j := ((continuous_path_speed c a b).add (continuous_path_speed c a (-b))).tendsto u
  simp only [z] at j
  have r : 0 ≤ ((d:ℝ)-1)/2 := by
    have : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  have t := (((Real.continuous_rpow_const r).comp
    (show Continuous profileWeight by unfold profileWeight; fun_prop)).tendsto u).mul (j.div_const 2)
  rw [zero_div,mul_zero] at t
  refine (t.mono_left (show edge u ≤ 𝓝 u from nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [eventually_interior hu] with x hx
  have q : g ∘ meridianPath a b =ᶠ[𝓝 x] g ∘ meridianPath a (-b) :=
    Eventually.mono (Icc_mem_nhds hx.1.1 hx.1.2) fun _ hy => e hy
  simp only [Function.comp_apply,← speed_eq c a b hx.1,← speed_eq c a (-b) hx.1,← q.deriv_eq]
  unfold fluxWeight
  rw [show (d:ℝ)/2 = (d-1)/2+1/2 by ring,Real.rpow_add (profile_weight_pos hx.1),← Real.sqrt_eq_rpow]
  ring

lemma profile_smooth (hd : 0 < d) (h : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (axis : ∀ x, (k*TiltedSphere.axisHeight a x)^2 = (k*height x)^2)
    (lat : ∀ x y, TiltedSphere.axisHeight a x = TiltedSphere.axisHeight a y → g x.val = g y.val) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f profileInterval ∧ (∀ t ∈ profileInterval, 0 < f t) ∧
      TiltedSphere.restrictToSphere g = f ∘ TiltedSphere.axisHeight a := by
  obtain ⟨b,hb⟩ := height_range hd a (show (0:ℝ) ∈ profileInterval by norm_num [profileInterval])
  change ⟪a.val,b.val⟫ = 0 at hb
  let f := g ∘ meridianPath a b.val
  have e : TiltedSphere.restrictToSphere g = f ∘ TiltedSphere.axisHeight a := by
    funext x
    have j : |TiltedSphere.axisHeight a x| ≤ 1 := by
      simpa [TiltedSphere.axisHeight] using abs_real_inner_le_norm a.val x.val
    obtain ⟨y,hy,r⟩ := path_pt hb (TiltedSphere.norm_val_eq_one b) (abs_le.mp j)
    exact (lat x y r.symm).trans (congrArg g hy)
  have pf (t) (ht : t ∈ profileInterval) : 0 < f t := by
    obtain ⟨x,hx,_⟩ := path_pt hb (TiltedSphere.norm_val_eq_one b) ht
    exact (p x).trans_eq (congrArg g hx)
  have c (t) (ht : t ∈ profileInterior) : ContDiffAt ℝ 2 f t :=
    h.1.contDiffAt.comp t (cont_diff_at_meridian_path a b.val ht)
  refine ⟨f,smooth_profile (D:=d) (k:=k) (c:=functional k v) ?_ pf,pf,e⟩
  refine ⟨Nat.cast_pos.mpr hd,(h.1.continuous.comp (continuous_meridian_path a b.val)).continuousOn,
    fun t ht => (c t ht).differentiableAt (by norm_num),
    fun t ht => ((c t ht).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero,
    ?_,profile_flux hd h.1 ?_⟩
  · intro t ht
    obtain ⟨x,rfl⟩ := height_range hd a (Ioo_subset_Icc_self ht)
    exact neg_eq_iff_eq_neg.mp (axial_equation h a x (axis x) e (c _ ht))
  intro t ht
  obtain ⟨x,hx,r⟩ := path_pt hb (TiltedSphere.norm_val_eq_one b) ht
  obtain ⟨y,hy,s⟩ := path_pt (a:=a) (b:= -b.val) (by simp [hb]) (by simp) ht
  simp only [Function.comp_apply,← hx,← hy]
  exact lat x y (r.trans s.symm)
end

section
open Set
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

lemma flip_height (x : unitSphere d) : height (flipPt (pole d) x) = -height x := by
  rw [← pole_height,← pole_height x]
  exact mirror_axis _ _

lemma strict_pole_order (hd : 0 < d) (hk : 0 < k) (reg : minimizerRegularity d k)
    (m : isMinimizer k v) (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (lat : ∀ x y : unitSphere d, height x = height y → g x.val = g y.val) :
    (∀ x : unitSphere d, 0 < height x → g (mirror (pole d) x.val) < g x.val) ∨
    (∀ x : unitSphere d, 0 < height x → g x.val < g (mirror (pole d) x.val)) := by
  have t := mirror_order hd reg m b p (pole d)
    (Or.inr fun x => by rw [flip_height,neg_sq])
  simp only [pole_height] at t
  rcases t with e|l|r
  · exfalso
    apply minimizer_not_even hd hk reg m b p
    intro x
    rcases lt_trichotomy (height x) 0 with h|h|h
    · have a : TiltedSphere.restrictToSphere g (flipPt (pole d) x) =
          TiltedSphere.restrictToSphere g (flipPt (pole d) (flipPt (pole d) x)) :=
        e _ (by rw [flip_height]; linarith)
      rwa [flip_twice] at a
    · exact lat _ _ (by rw [flip_height,h,neg_zero])
    exact (e x h).symm
  · exact Or.inr l
  exact Or.inl r

lemma orient_axis (hd : 0 < d) (hk : 0 ≤ k) (reg : minimizerRegularity d k)
    (m : isMinimizer k v) (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (l : latitude g k) :
    ∃ (a : unitSphere d) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ x, k*TiltedSphere.axisHeight a x = ε*(k*height x)) ∧
      (∀ x y, TiltedSphere.axisHeight a x = TiltedSphere.axisHeight a y → g x.val = g y.val) ∧
      (0 < k → ∀ x y, 0 < TiltedSphere.axisHeight a x → TiltedSphere.axisHeight a y = -TiltedSphere.axisHeight a x →
        g y.val < g x.val) := by
  obtain ⟨a,ha,la⟩ := l
  rcases hk.eq_or_lt with rfl|hk
  · exact ⟨a,1,Or.inl rfl,by simp,la,by simp⟩
  have t (x y : unitSphere d) (e : height x = height y) : g x.val = g y.val :=
    la x y (mul_left_cancel₀ hk.ne' (by rw [ha,ha,e]))
  rcases strict_pole_order hd hk reg m b p t with h|h
  · refine ⟨pole d,1,Or.inl rfl,by simp [pole_height],?_,?_⟩
    · simpa only [pole_height] using t
    intro _ x y hx hy
    simp only [pole_height] at hx hy
    exact (t y (flipPt (pole d) x) (by rw [flip_height,hy])).trans_lt (h x hx)
  let a' : unitSphere d := ⟨-(pole d).val,by simp⟩
  have e (x) : TiltedSphere.axisHeight a' x = -height x := by rw [← pole_height]; simp [a',TiltedSphere.axisHeight]
  refine ⟨a',-1,Or.inr rfl,by simp [e],?_,?_⟩
  · intro x y he
    exact t x y (by simpa [e] using he)
  intro _ x y hx hy
  simp only [e] at hx hy
  exact (h y (by linarith)).trans_eq (t (flipPt (pole d) y) x (by rw [flip_height]; linarith))
end

section
open Set
open scoped ContDiff

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

theorem ordered_log (hd : 0 < d) (hk : 0 ≤ k) (reg : minimizerRegularity d k)
    (m : isMinimizer k v) (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (l : latitude g k) : orderedLog g k := by
  obtain ⟨a,ε,s,axis,lat,north⟩ := orient_axis hd hk reg m b p l
  have sq (x) : (k*TiltedSphere.axisHeight a x)^2 = (k*height x)^2 := by
    rw [axis]
    rcases s with rfl|rfl <;> simp
  obtain ⟨f,c,pf,e⟩ := profile_smooth hd b p sq lat
  refine ⟨a,ε,fun t => 2*Real.log (f t),s,axis,
    contDiffOn_const.mul (c.log fun t ht => (pf t ht).ne'),?_,?_⟩
  · intro j t ht
    have r : t ∈ profileInterval := ⟨by linarith [ht.1],ht.2.le⟩
    have q : -t ∈ profileInterval := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    obtain ⟨x,hx⟩ := height_range hd a r
    obtain ⟨y,hy⟩ := height_range hd a q
    have u := north j x y (by rw [hx]; exact ht.1) (by rw [hx,hy])
    have w : f (-t) < f t := by
      have z : TiltedSphere.restrictToSphere g y < TiltedSphere.restrictToSphere g x := u
      simpa only [e,Function.comp_apply,hx,hy] using z
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (pf _ q) w) (by norm_num)
  rw [e]
  funext x
  have r : |TiltedSphere.axisHeight a x| ≤ 1 := by
    simpa [TiltedSphere.axisHeight] using abs_real_inner_le_norm a.val x.val
  simp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (pf _ (abs_le.mp r))]

theorem profile_using_variation (hd : 0 < d) (hk : 0 ≤ k) (vary : firstVariation d k) :
    ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g →
      (∀ x : unitSphere d, 0 < g x.val) → latitude g k → fixedSign v ∧ orderedLog g k :=
  fun _ _ m b p l => ⟨fixed_sign hd m b p,ordered_log hd hk (regular_of_variation hd vary) m b p l⟩
end

end TiltedSphere
