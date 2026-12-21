import TiltedSphere.Analysis.Density
import TiltedSphere.Analysis.Regularity

/-! Pair points across perpendicular mirrors and track the weak gradient under reflection. Show that sorting preserves minimality and forces strict order or symmetry. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory

theorem integral_pair_positive {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {R : X → X} (cr : Continuous R) (mr : MeasurePreserving R μ μ)
    {h f : X → ℝ} (ch : Continuous h) (cf : Continuous f)
    (flip : ∀ x, h (R x) = -h x) :
    (∫ x, h x*f x ∂μ) = ∫ x, max (h x) 0*(f x-f (R x)) ∂μ := by
  let p := fun x => max (h x) 0*f x
  let q := fun x => max (-h x) 0*f x
  have cp : Continuous p := by unfold p; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  have inv : (∫ x, q (R x) ∂μ) = ∫ x, q x ∂μ :=
    (integral_map mr.measurable.aemeasurable cq.aestronglyMeasurable).symm.trans
      (by rw [mr.map_eq])
  have I (u : X → ℝ) (c : Continuous u) : Integrable u μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (fun x => h x*f x) = fun x => p x - q x := by
    funext x
    unfold p q
    rcases le_total (h x) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)]; ring
    rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l)]; ring
  rw [e,integral_sub (I _ cp) (I _ cq),← inv,← integral_sub (I _ cp) (I (fun x => q (R x)) (cq.comp cr))]
  apply integral_congr_ae
  filter_upwards with x
  simp [p,q,flip,mul_sub]
end

section
open MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {d : ℕ}

def mirror (a : unitSphere d) := (ℝ ∙ a.val)ᗮ.reflection
lemma mirror_axis (a x : unitSphere d) :
    TiltedSphere.axisHeight a (act (mirror a) x) = -TiltedSphere.axisHeight a x := by
  have e := (mirror a).inner_map_map a.val x.val
  have n : mirror a a.val = -a.val := reflection_orthogonalComplement_singleton_eq_neg _
  rw [n,inner_neg_left] at e
  exact (neg_eq_iff_eq_neg.mp e)
lemma mirror_transverse {a b : unitSphere d} (h : ⟪b.val,a.val⟫ = 0) (x : unitSphere d) :
    TiltedSphere.axisHeight b (act (mirror a) x) = TiltedSphere.axisHeight b x := by
  have e := (mirror a).inner_map_map b.val x.val
  have n : mirror a b.val = b.val :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr h)
  rw [n] at e
  exact e

theorem fold_moment (a : unitSphere d) (ha : height a = 0) {g : ambientSpace d → ℝ} (cg : Continuous g) :
    (∫ x, folded a g (g ∘ mirror a) (g ∘ mirror (pole d))
      (g ∘ mirror a ∘ mirror (pole d)) x ∂sigma d) =
      ∫ x, TiltedSphere.axisHeight a x * (height x * g x.val^2) ∂sigma d := by
  let X := act (mirror a)
  let Zr := act (mirror (pole d))
  have ort : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
  have zx (x : unitSphere d) : height (X x) = height x := by
    rw [← pole_height,← pole_height x]
    exact mirror_transverse ort x
  have xz (x : unitSphere d) : TiltedSphere.axisHeight a (Zr x) = TiltedSphere.axisHeight a x :=
    mirror_transverse (by rw [real_inner_comm]; exact ort) x
  have zz (x : unitSphere d) : height (Zr x) = -height x := by
    rw [← pole_height,← pole_height x]
    exact mirror_axis _ _
  have ch : Continuous (TiltedSphere.axisHeight a) := by unfold TiltedSphere.axisHeight; fun_prop
  have cz : Continuous (height (d:=d)) := by unfold height; fun_prop
  have cx : Continuous X := act_cont _
  let f := fun x : unitSphere d => max (TiltedSphere.axisHeight a x) 0*(g x.val^2-g (X x).val^2)
  have cf : Continuous f := by unfold f; fun_prop
  rw [integral_pair_positive cx (sigma_invariant _) ch
    (show Continuous (fun x : unitSphere d => height x*g x.val^2) by fun_prop) (mirror_axis a)]
  trans ∫ x, height x * f x ∂sigma d
  · rw [integral_pair_positive (act_cont _) (sigma_invariant _) cz cf zz]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [xz]
    simp only [folded,X,act,Function.comp_apply]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [zx]
    ring
end

section
open Filter Topology InnerProductSpace

variable {d : ℕ}

lemma second_line {F : ambientSpace d → ℝ} {y : ambientSpace d} (h : ContDiffAt ℝ 2 F y) (v : ambientSpace d) :
    deriv (deriv (fun t : ℝ => F (y+t • v))) 0 =
      iteratedFDeriv ℝ 2 F y ![v,v] := by
  let L := fun t : ℝ => y+t • v
  have dl (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using (((hasDerivAt_id' t).smul_const v).const_add y)
  have l0 : L 0 = y := by simp [L]
  have e : deriv (F ∘ L) =ᶠ[𝓝 0] fun t => fderiv ℝ F (L t) v := by
    have H : ContDiffAt ℝ 2 F (L 0) := by rwa [l0]
    filter_upwards [(dl 0).continuousAt.eventually (H.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  have c : ContDiffAt ℝ 1 (fderiv ℝ F) (L 0) := by
    rw [l0]; exact h.fderiv_right le_rfl
  have a := (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (dl 0)
  change deriv (deriv (F ∘ L)) 0 = _
  rw [e.deriv_eq]
  refine (a.clm_apply (hasDerivAt_const (0:ℝ) v)).deriv.trans ?_
  simp [iteratedFDeriv_two_apply,l0]

theorem lap_isometry {g : ambientSpace d → ℝ} (cg : ContDiff ℝ 2 g)
    (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (x : unitSphere d) :
    sphereLaplacian (g ∘ R) x = sphereLaplacian g (act R x) := by
  let F := g ∘ TiltedSphere.normalizeVector
  let y := R x.val
  have h : ContDiffAt ℝ 2 F y :=
    cg.contDiffAt.comp y (TiltedSphere.smooth_unit (TiltedSphere.val_ne_zero (act R x)))
  let B := EuclideanSpace.basisFun (Fin (d+1)) ℝ
  trans (Laplacian.laplacian F) y
  · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F (B.map R)]
    apply Finset.sum_congr rfl
    intro i _
    refine Eq.trans ?_ (second_line h (B.map R i))
    have e : (fun t : ℝ => (g ∘ R) (TiltedSphere.normalizeVector (TiltedSphere.coordinateLine x.val i t))) =
        fun t : ℝ => F (y+t • B.map R i) := by
      funext t
      have n := R.norm_map (x.val+t • EuclideanSpace.single i (1:ℝ))
      rw [map_add,map_smul] at n
      simp [n,TiltedSphere.normalizeVector,TiltedSphere.coordinateLine,F,y,B,EuclideanSpace.basisFun_apply]
    exact congrArg (fun u : ℝ → ℝ => deriv (deriv u) 0) e
  · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F B]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [B,EuclideanSpace.basisFun_apply] using (second_line h (B i)).symm
end

section
open Submodule
open scoped RealInnerProductSpace
variable {d : ℕ} {k c : ℝ} {g : ambientSpace d → ℝ}
theorem classicalSolution.map (e : classicalSolution (potential k c) g) (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d)
    (h : ∀ x, height (act R x)^2 = height x^2) : classicalSolution (potential k c) (g ∘ R) := by
  refine ⟨e.1.comp R.contDiff,fun x => e.2.1 (act R x),?_⟩
  intro x
  rw [lap_isometry e.1,e.2.2,potential,h]
  rfl

theorem commute_mirror {a b : unitSphere d} (h : ⟪b.val,a.val⟫ = 0) (x : unitSphere d) :
    mirror a (mirror b x.val) = mirror b (mirror a x.val) := by
  have fix : mirror a b.val = b.val :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr h)
  have f (y : ambientSpace d) : mirror b y = -(2 • (⟪b.val,y⟫ / ‖b.val‖^2) • b.val - y) := by
    rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply]; simp
  have e : ⟪b.val,mirror a x.val⟫ = ⟪b.val,x.val⟫ := mirror_transverse h x
  rw [f,f,map_neg,map_sub,map_nsmul,map_smul,fix,e]
end

section
open MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {d : ℕ} {k c : ℝ} {g : ambientSpace d → ℝ}

lemma quarter_point (a : unitSphere d) (ha : height a = 0) : (TiltedSphere.openWedge a height).Nonempty := by
  let b := pole d
  let u := a.val+b.val
  have e : ⟪b.val,a.val⟫ = 0 := (pole_height a).trans ha
  have l : ⟪a.val,u⟫ = 1 := by
    unfold u
    rw [inner_add_right,real_inner_comm b.val a.val,e]
    simp
  have r : ⟪b.val,u⟫ = 1 := by simp [u,inner_add_right,e]
  have n : u ≠ 0 := by intro h; simp [h] at l
  let x : unitSphere d := ⟨‖u‖⁻¹ • u,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) n⟩
  refine ⟨x,?_,?_⟩
  · change 0 < ⟪a.val,‖u‖⁻¹ • u⟫
    rw [real_inner_smul_right,l,mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr n)
  · rw [← pole_height]
    change 0 < ⟪b.val,‖u‖⁻¹ • u⟫
    rw [real_inner_smul_right,r,mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr n)

lemma fix_mirror (a x : unitSphere d) (h : TiltedSphere.axisHeight a x = 0) : mirror a x.val = x.val :=
  reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr h)

theorem two_orders (hd : 0 < d) (e : classicalSolution (potential k c) g)
    (a : unitSphere d) (ha : height a = 0)
    (side : ∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g (mirror a x.val) < g x.val)
    (north : ∀ x : unitSphere d, 0 < height x → g (mirror (pole d) x.val) < g x.val) :
    (∫ x, TiltedSphere.axisHeight a x * (height x * g x.val^2) ∂sigma d) ≠ 0 := by
  intro zero
  have ort : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
  have zx (x : unitSphere d) : height (act (mirror a) x) = height x := by
    rw [← pole_height,← pole_height x]
    exact mirror_transverse ort x
  have zz (x : unitSphere d) : height (act (mirror (pole d)) x)^2 = height x^2 := by
    rw [← pole_height,← pole_height x,mirror_axis,neg_sq]
  have ex := e.map (mirror a) (fun x => by rw [zx])
  have cv : Continuous (potential (d:=d) k c) := by unfold potential height; fun_prop
  refine no_cross (a:=a) hd cv ⟨e,ex,e.map _ zz,ex.map _ zz,?_,?_,fun x _ => side x,
    ?_,quarter_point a ha,?_⟩
  · intro x _ h
    simp only [Function.comp_apply,commute_mirror ort,fix_mirror a x h,and_self]
  · intro x _ h
    have l := fix_mirror (pole d) x ((pole_height x).trans h)
    simp [l]
  · intro x hx
    refine ⟨side (act (mirror (pole d)) x) ?_,north x hx.2,?_⟩
    · rw [mirror_transverse (show ⟪a.val,(pole d).val⟫ = 0 by rw [real_inner_comm]; exact ort)]
      exact hx.1
    · simp only [Function.comp_apply,commute_mirror ort]
      exact north (act (mirror a) x) (by rw [zx]; exact hx.2)
  · exact (fold_moment a ha e.1.continuous).trans zero
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma int_act (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (u : unitSphere d → ℝ) :
    (∫ x, u (act R x) ∂sigma d) = ∫ x, u x ∂sigma d := by
  have emb : MeasurableEmbedding (act R) :=
    ((act_cont R).isClosedEmbedding (by
      intro x y e
      exact Subtype.ext (R.injective (congrArg Subtype.val e)))).measurableEmbedding
  exact (emb.integral_map (μ:=sigma d) u).symm.trans (by rw [(sigma_invariant R).map_eq])

lemma grad_act (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (φ : ambientSpace d → ℝ) (c : ContDiff ℝ ∞ φ)
    (x : unitSphere d) (a : ambientSpace d) :
    ⟪tangentGradient (φ ∘ R.symm) (act R x),R a⟫ = ⟪tangentGradient φ x,a⟫ := by
  have h := c.differentiable (by simp)
  have hc := (h.comp R.symm.differentiable)
  unfold tangentGradient
  simp only [inner_sub_left,real_inner_smul_left,act,R.inner_map_map,
    inner_gradient_left (hc _),inner_gradient_left (h _)]
  rw [fderiv_comp _ (h _) (R.symm.differentiable _)]
  rw [show fderiv ℝ (⇑R.symm) (R x.val) = R.symm.toContinuousLinearEquiv.toContinuousLinearMap from
    R.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  simp

lemma isWeakGradient.pull (h : isWeakGradient f G) (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) :
    isWeakGradient (f ∘ act R) (fun x => R.symm (G (act R x))) := by
  have m := sigma_invariant R
  refine ⟨h.1.comp_measurePreserving m,?_,?_,?_⟩
  · have l := h.2.1.comp_measurePreserving m
    exact l.of_le (R.symm.continuous.comp_aestronglyMeasurable l.1)
      (ae_of_all _ fun x => by simp)
  · filter_upwards [m.quasiMeasurePreserving.ae h.2.2.1] with x hx
    rw [← R.inner_map_map,R.apply_symm_apply]
    exact hx
  · intro a φ c
    have e := h.2.2.2 (R a) (φ ∘ R.symm) (c.comp R.symm.contDiff)
    rw [← int_act R,← int_act R (fun y => f y * _)] at e
    simp_rw [grad_act R φ c] at e
    simpa only [LinearIsometryEquiv.symm_symm,Function.comp_apply,act,R.symm_apply_apply,R.inner_map_map,
      LinearIsometryEquiv.inner_map_eq_flip] using e

lemma energy_pull (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (G : unitSphere d → ambientSpace d) :
    dirichletEnergy (fun x => R.symm (G (act R x))) = dirichletEnergy G := by
  simpa only [dirichletEnergy,LinearIsometryEquiv.norm_map] using int_act R (fun x => ‖G x‖^2)
end

section
open MeasureTheory

variable {d : ℕ}

def flipPt (a : unitSphere d) := act (mirror a)
@[simp] lemma flip_twice (a x : unitSphere d) : flipPt a (flipPt a x) = x :=
  Subtype.ext (Submodule.reflection_involutive _ _)

lemma paired_le (a : unitSphere d) {f g : unitSphere d → ℝ} (i : Integrable f (sigma d))
    (j : Integrable g (sigma d))
    (l : ∀ x, f x + f (flipPt a x) ≤ g x + g (flipPt a x)) :
    ∫ x, f x ∂sigma d ≤ ∫ x, g x ∂sigma d := by
  have m := sigma_invariant (mirror a)
  have e := integral_mono (i.add (m.integrable_comp_of_integrable i))
    (j.add (m.integrable_comp_of_integrable j)) l
  rw [integral_add' i (m.integrable_comp_of_integrable i),
    integral_add' j (m.integrable_comp_of_integrable j)] at e
  simp only [Function.comp_def,int_act] at e
  linarith

def pairExchange (a : unitSphere d) (f g : unitSphere d → ℝ) :=
  ∀ x, (g x = f x ∧ g (flipPt a x) = f (flipPt a x)) ∨
    (g x = f (flipPt a x) ∧ g (flipPt a x) = f x)

lemma pairExchange.integral {a : unitSphere d} {f g : unitSphere d → ℝ} (e : pairExchange a f g)
    (cf : Continuous f) (cg : Continuous g) {w : unitSphere d → ℝ} (cw : Continuous w)
    (inv : ∀ x, w (flipPt a x) = w x) {u : ℝ → ℝ} (cu : Continuous u) :
    (∫ x, w x * u (g x) ∂sigma d) = ∫ x, w x * u (f x) ∂sigma d := by
  have i := (cw.mul (cu.comp cg)).integrable_of_hasCompactSupport
    (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  have j := (cw.mul (cu.comp cf)).integrable_of_hasCompactSupport
    (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  have h (x) : w x*u (g x)+w (flipPt a x)*u (g (flipPt a x)) =
      w x*u (f x)+w (flipPt a x)*u (f (flipPt a x)) := by
    rcases e x with ⟨l,r⟩|⟨l,r⟩ <;> rw [inv,l,r]
    ring
  exact le_antisymm (paired_le a i j fun x => (h x).le)
    (paired_le a j i fun x => (h x).ge)
end

section
open Set
open scoped RealInnerProductSpace

variable {d : ℕ}
lemma hemi_connected (a : unitSphere d) : IsPreconnected {x | 0 < TiltedSphere.axisHeight a x} := by
  let U := {x : ambientSpace d | 0 < ⟪a.val,x⟫}
  have cv : Convex ℝ U := convex_halfSpace_gt (innerSL ℝ a.val).toLinearMap.isLinear 0
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  have nz (x : U) : x.val ≠ 0 := by
    intro e
    have h : 0 < ⟪a.val,x.val⟫ := x.property
    simp [e] at h
  let F : U → unitSphere d := fun x => ⟨‖x.val‖⁻¹ • x.val,by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) (nz x)⟩
  have c : Continuous F :=
    ((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul
      continuous_subtype_val).subtype_mk _
  have e : range F = {x | 0 < TiltedSphere.axisHeight a x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change 0 < ⟪a.val,‖y.val‖⁻¹ • y.val⟫
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nz y))) y.property
    · intro h
      exact ⟨⟨x.val,h⟩,Subtype.ext (by simp [F])⟩
  rw [← e]
  exact isPreconnected_range c
end

section
open MeasureTheory Submodule Metric
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {g : ambientSpace d → ℝ}

lemma mirror_dist (a x : unitSphere d) :
    dist x.val (mirror a x.val) = 2*|TiltedSphere.axisHeight a x| := by
  rw [dist_eq_norm,mirror,reflection_orthogonal_apply,reflection_singleton_apply]
  have e : x.val - -(2 • (⟪a.val,x.val⟫ / ((‖a.val‖ : ℝ)^2)) • a.val - x.val) =
      (2*TiltedSphere.axisHeight a x) • a.val := by
    simp [TiltedSphere.axisHeight,two_smul]
    module
  simp at e
  simp [e,norm_smul]

lemma gap_bound (a : unitSphere d) (c : ContDiff ℝ 2 g) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : unitSphere d, |g x.val-g (mirror a x.val)| ≤ L*|TiltedSphere.axisHeight a x| := by
  obtain ⟨K,h⟩ := c.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : ambientSpace d) 1) (isCompact_closedBall _ _)
  refine ⟨K*2+1,by positivity,?_⟩
  intro x
  have b := h.dist_le_mul x.val (by simp) (mirror a x.val) (by simp)
  rw [Real.dist_eq,mirror_dist] at b
  linarith [abs_nonneg (TiltedSphere.axisHeight a x)]

lemma polarity_pos {L : ℝ} (p : 0 < L) (t : ℝ) :
    polarity (L*t) = polarity t := by
  simp [polarity,mul_pos_iff_of_pos_left p,show L*t < 0 ↔ t < 0 by simpa using mul_lt_mul_iff_right₀ p (b:=t) (c:=0)]

lemma isWeakGradient.orient (rule : modulusRule d) (a : unitSphere d) {f : unitSphere d → ℝ} {F : unitSphere d → ambientSpace d}
    (h : isWeakGradient f F) {L : ℝ} (p : 0 < L) (b : ∀ x, |f x| ≤ L*|TiltedSphere.axisHeight a x|) :
    isWeakGradient (fun x => polarity (TiltedSphere.axisHeight a x)*|f x|)
      (fun x => polarity (TiltedSphere.axisHeight a x) • polarity (f x) • F x) := by
  have q : 0 < L+1 := by linarith
  have r := (smooth_weak_gradient d (fun y => ⟪a.val,y⟫) (innerSL ℝ a.val).contDiff).scale (L+1)
  have w (x : unitSphere d) : abs |f x| < |(L+1)*TiltedSphere.axisHeight a x| ∨
      |f x| = 0 ∧ (L+1)*TiltedSphere.axisHeight a x = 0 := by
    rw [abs_abs,abs_mul,abs_of_pos q]
    rcases (abs_nonneg (TiltedSphere.axisHeight a x)).eq_or_lt with e|e
    · right
      have u := b x; rw [← e,mul_zero] at u
      exact ⟨le_antisymm u (abs_nonneg _),by rw [abs_eq_zero.mp e.symm,mul_zero]⟩
    left
    nlinarith [b x]
  have j := (rule _ _ h).gate rule r w
  simpa only [TiltedSphere.restrictToSphere,TiltedSphere.axisHeight,polarity_pos q] using j
end

section
open MeasureTheory

variable {d : ℕ} (a : unitSphere d) (f : unitSphere d → ℝ)

def sortPair (x : unitSphere d) := if 0 ≤ TiltedSphere.axisHeight a x then max (f x) (f (flipPt a x))
  else min (f x) (f (flipPt a x))

lemma on_wall (x : unitSphere d) (h : TiltedSphere.axisHeight a x = 0) : flipPt a x = x :=
  Subtype.ext (fix_mirror a x h)

lemma sort_cont (cf : Continuous f) : Continuous (sortPair a f) := by
  have cr := cf.comp (show Continuous (flipPt a) from act_cont _)
  apply Continuous.if_le (cf.max cr) (cf.min cr) continuous_const
    (show Continuous (TiltedSphere.axisHeight a) by unfold TiltedSphere.axisHeight; fun_prop)
  intro x e
  simp [on_wall a x e.symm]

lemma sort_exchange : pairExchange a f (sortPair a f) := by
  intro x
  have e : TiltedSphere.axisHeight a (flipPt a x) = -TiltedSphere.axisHeight a x := mirror_axis a x
  unfold sortPair
  rw [flip_twice,e]
  rcases lt_trichotomy (TiltedSphere.axisHeight a x) 0 with l|l|l
  · rw [if_neg l.not_ge,if_pos (neg_nonneg.mpr l.le)]
    rcases le_total (f x) (f (flipPt a x)) with s|s
    · exact Or.inl ⟨min_eq_left s,max_eq_left s⟩
    exact Or.inr ⟨min_eq_right s,max_eq_right s⟩
  · simp [on_wall a x l]
  rw [if_pos l.le,if_neg (neg_neg_of_pos l).not_ge]
  rcases le_total (f x) (f (flipPt a x)) with s|s
  · exact Or.inr ⟨max_eq_right s,min_eq_right s⟩
  exact Or.inl ⟨max_eq_left s,min_eq_left s⟩

lemma sort_formula (x : unitSphere d) :
    sortPair a f x = (1/2:ℝ)*((f x+1*f (flipPt a x))+
      1*(polarity (TiltedSphere.axisHeight a x)*|f x+ -1*f (flipPt a x)|)) := by
  simp only [sortPair,one_mul,neg_one_mul,← sub_eq_add_neg]
  rcases lt_trichotomy (TiltedSphere.axisHeight a x) 0 with l|l|l
  · rw [if_neg l.not_ge,show polarity (TiltedSphere.axisHeight a x) = -1 by simp [polarity,l,l.not_gt]]
    rcases le_total (f x) (f (flipPt a x)) with s|s
    · rw [min_eq_left s,abs_of_nonpos (sub_nonpos.mpr s)]; ring
    rw [min_eq_right s,abs_of_nonneg (sub_nonneg.mpr s)]; ring
  · simp [on_wall a x l]; ring
  rw [if_pos l.le,show polarity (TiltedSphere.axisHeight a x) = 1 by simp [polarity,l]]
  rcases le_total (f x) (f (flipPt a x)) with s|s
  · rw [max_eq_right s,abs_of_nonpos (sub_nonpos.mpr s)]; ring
  rw [max_eq_left s,abs_of_nonneg (sub_nonneg.mpr s)]; ring
end

section
open MeasureTheory

variable {d : ℕ} (a : unitSphere d) (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d)

def choice (x : unitSphere d) :=
  polarity (TiltedSphere.axisHeight a x) * polarity (f x - f (flipPt a x))
def blend (s : ℝ) (u v : ambientSpace d) := (1/2:ℝ) • (u+v+s • (u-v))
def sortField (x : unitSphere d) :=
  blend (choice a f x) (G x) ((mirror a).symm (G (flipPt a x)))

lemma choice_flip (x : unitSphere d) : choice a f (flipPt a x) = choice a f x := by
  have n (t : ℝ) : polarity (-t) = -polarity t := by
    unfold polarity
    split_ifs <;> linarith
  unfold choice
  rw [flip_twice,show TiltedSphere.axisHeight a (flipPt a x) = _ from mirror_axis a x,
    ← neg_sub (f x),n,n,neg_mul_neg]

lemma choice_range (x : unitSphere d) :
    choice a f x = 0 ∨ choice a f x = 1 ∨ choice a f x = -1 := by
  unfold choice polarity
  split_ifs <;> norm_num

lemma blend_bound {s : ℝ} (h : s=0 ∨ s=1 ∨ s= -1) (u v : ambientSpace d) :
    ‖blend s u v‖^2 ≤ ((1+s)/2)*‖u‖^2 + ((1-s)/2)*‖v‖^2 := by
  rcases h with rfl|rfl|rfl
  · simp only [blend,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith [parallelogram_law_with_norm ℝ u v,sq_nonneg ‖u-v‖]
  · rw [show blend 1 u v = u by unfold blend; module]
    norm_num
  rw [show blend (-1) u v = v by unfold blend; module]
  norm_num

lemma sort_cost (x : unitSphere d) :
    ‖sortField a f G x‖^2 + ‖sortField a f G (flipPt a x)‖^2 ≤
      ‖G x‖^2 + ‖G (flipPt a x)‖^2 := by
  unfold sortField
  rw [choice_flip,flip_twice]
  have e (u v : ambientSpace d) := blend_bound (choice_range a f x) u ((mirror a).symm v)
  simp only [LinearIsometryEquiv.norm_map] at e
  linarith [e (G x) (G (flipPt a x)),e (G (flipPt a x)) (G x)]

theorem weak_sort (rule : modulusRule d) {g : ambientSpace d → ℝ} (c : ContDiff ℝ 2 g)
    (h : isWeakGradient (TiltedSphere.restrictToSphere g) G) :
    isWeakGradient (sortPair a (TiltedSphere.restrictToSphere g)) (sortField a (TiltedSphere.restrictToSphere g) G) := by
  have r := h.pull (mirror a)
  obtain ⟨L,p,b⟩ := gap_bound a c
  have q := (h.linear r (-1)).orient rule a p (by
    intro x
    simp only [neg_one_mul,← sub_eq_add_neg]
    exact b x)
  have w := (h.linear r 1).half q 1
  convert w using 1
  · exact funext (sort_formula a _)
  · funext x
    simp only [sortField,blend,choice,flipPt,Function.comp_apply,one_smul,
      neg_one_smul,neg_one_mul,← sub_eq_add_neg,mul_smul]
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ} {f u : unitSphere d → ℝ}
    {G U : unitSphere d → ambientSpace d}

lemma perturbation_congr (e : ∀ᵐ x ∂sigma d, f x^2 = u x^2) : perturbation k f = perturbation k u := by
  unfold perturbation
  have a : (∫ x, f x^2*Real.log (f x^2) ∂sigma d) =
      ∫ x, u x^2*Real.log (u x^2) ∂sigma d := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]
  rw [a]
  congr 2
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx]

lemma pairExchange.cost {a : unitSphere d} (e : pairExchange a f u)
    (cf : Continuous f) (cu : Continuous u)
    (inv : k = 0 ∨ ∀ x, height (flipPt a x)^2 = height x^2) :
    (∫ x, u x^2 ∂sigma d) = (∫ x, f x^2 ∂sigma d) ∧ perturbation k u = perturbation k f := by
  have c : Continuous (fun t : ℝ => t^2) := by fun_prop
  have q {u : ℝ → ℝ} (h : Continuous u) := e.integral cf cu (continuous_const (y:=(1:ℝ))) (fun _ => rfl) h
  have t := q (Real.continuous_mul_log.comp c)
  have m := q c
  simp only [one_mul,Function.comp_apply] at t m
  rcases inv with rfl|inv
  · exact ⟨m,by unfold perturbation; rw [t]; simp⟩
  have j := e.integral cf cu (show Continuous (fun x : unitSphere d => height x^2) by unfold height; fun_prop) inv c
  exact ⟨m,by unfold perturbation; rw [t,j]⟩

lemma lower_pair (m : isMinimizer k v) (h : isWeakGradient f G)
    (n : (∫ x, f x^2 ∂sigma d) = 1) (p : perturbation k f = perturbation k v.1)
    (l : dirichletEnergy G ≤ dirichletEnergy v.2) : isMinimizer k (f,G) ∧ dirichletEnergy G = dirichletEnergy v.2 ∧ functional k (f,G) = functional k v := by
  have a : (f,G) ∈ admissible d := ⟨h,n⟩
  have e := m.2 (f,G) a
  have r : functional k (f,G) ≤ functional k v := add_le_add l p.le
  refine ⟨⟨a,fun w b => r.trans (m.2 w b)⟩,le_antisymm l ?_,le_antisymm r e⟩
  change dirichletEnergy v.2 + perturbation k v.1 ≤ dirichletEnergy G + perturbation k f at e
  rw [p] at e
  exact le_of_add_le_add_right e

lemma abs_min (rule : modulusRule d) (m : isMinimizer k v) (b : minimizerRepresentative k v g) :
    ∃ G, isMinimizer k (TiltedSphere.restrictToSphere g,G) ∧ dirichletEnergy G = dirichletEnergy v.2 ∧ functional k (TiltedSphere.restrictToSphere g,G) = functional k v := by
  have h := (rule _ _ m.1.1).congr_ae (g:=TiltedSphere.restrictToSphere g) b.2.2.2.1
  refine ⟨_,lower_pair m h b.2.2.1 (perturbation_congr ?_) ?_⟩
  · filter_upwards [b.2.2.2.1] with x hx
    rw [TiltedSphere.restrictToSphere,← hx,sq_abs]
  apply integral_mono h.2.1.norm.integrable_sq m.1.1.2.1.norm.integrable_sq
  intro x
  dsimp only
  unfold polarity
  split_ifs <;> simp
end

section
open MeasureTheory
variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
theorem sorted_minimum (rule : modulusRule d) (m : isMinimizer k v) (b : minimizerRepresentative k v g)
    (a : unitSphere d) (inv : k = 0 ∨ ∀ x, height (flipPt a x)^2 = height x^2) :
    ∃ G, isMinimizer k (sortPair a (TiltedSphere.restrictToSphere g),G) ∧ dirichletEnergy G = dirichletEnergy v.2 ∧
      functional k (sortPair a (TiltedSphere.restrictToSphere g),G) = functional k v := by
  obtain ⟨G,mg,eg,jg⟩ := abs_min rule m b
  have h : isWeakGradient (TiltedSphere.restrictToSphere g) G := mg.1.1
  have hs := weak_sort a G rule b.1 h
  have cf : Continuous (TiltedSphere.restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  obtain ⟨n,p⟩ := (sort_exchange a _).cost (k:=k) cf (sort_cont a _ cf) inv
  have l := paired_le a hs.2.1.norm.integrable_sq h.2.1.norm.integrable_sq
    (sort_cost a (TiltedSphere.restrictToSphere g) G)
  obtain ⟨ms,es,js⟩ := lower_pair mg hs (n.trans b.2.2.1) p l
  exact ⟨_,ms,es.trans eg,js.trans jg⟩
end

section
open MeasureTheory Set

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

theorem mirror_order_of_modulus (rule : modulusRule d) (reg : minimizerRegularity d k)
    (m : isMinimizer k v) (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (a : unitSphere d) (inv : k = 0 ∨ ∀ x, height (flipPt a x)^2 = height x^2) :
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g x.val = g (mirror a x.val)) ∨
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g x.val < g (mirror a x.val)) ∨
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g (mirror a x.val) < g x.val) := by
  obtain ⟨G,ms,_,eq⟩ := sorted_minimum rule m b a inv
  obtain ⟨u,bu⟩ := reg _ ms
  have c : Continuous (TiltedSphere.restrictToSphere u) := bu.1.continuous.comp continuous_subtype_val
  have cf : Continuous (TiltedSphere.restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  have same := (c.ae_eq_iff_eq (sort_cont a _ cf) (μ:=sigma d)).mp (by
    filter_upwards [bu.2.2.2.1] with x hx
    have l : 0 ≤ sortPair a (TiltedSphere.restrictToSphere g) x := by
      unfold sortPair
      split
      · exact le_max_of_le_left (p x).le
      exact le_min (p x).le (p (flipPt a x)).le
    exact hx.symm.trans (abs_of_nonneg l))
  have ea : classicalSolution (potential k (functional k v)) g := ⟨b.1,p,b.2.2.2.2⟩
  have eb : classicalSolution (potential k (functional k v)) (g ∘ mirror a) := by
    rcases inv with rfl|inv
    · refine ⟨b.1.comp (mirror a).contDiff,fun x => p (flipPt a x),?_⟩
      intro x
      rw [lap_isometry b.1,ea.2.2]
      simp [potential,act]
    exact ea.map (mirror a) inv
  have eu := bu.2.2.2.2
  rw [eq] at eu
  have op : IsOpen {x | 0 < TiltedSphere.axisHeight a x} :=
    isOpen_lt continuous_const (by unfold TiltedSphere.axisHeight; fun_prop)
  refine one_mirror op (hemi_connected a) (by unfold potential height; fun_prop) b.1 eb.1 bu.1
    ea.2.2 eb.2.2 eu p eb.2.1 ?_
  intro x hx
  exact (congrFun same x).trans (if_pos (le_of_lt hx))
end

section
open MeasureTheory

variable {d : ℕ} {k : ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

theorem mirror_order (hd : 0 < d) (reg : minimizerRegularity d k)
    (m : isMinimizer k v) (b : minimizerRepresentative k v g) (p : ∀ x : unitSphere d, 0 < g x.val)
    (a : unitSphere d) (inv : k = 0 ∨ ∀ x, height (flipPt a x)^2 = height x^2) :
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g x.val = g (mirror a x.val)) ∨
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g x.val < g (mirror a x.val)) ∨
    (∀ x : unitSphere d, 0 < TiltedSphere.axisHeight a x → g (mirror a x.val) < g x.val) :=
  mirror_order_of_modulus (weak_gradient_modulus hd) reg m b p a inv

lemma regular_of_variation (hd : 0 < d) (v : firstVariation d k) : minimizerRegularity d k :=
  regular_of v (holder_step hd k) (schauder_regularity hd)
end

end TiltedSphere
