import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Differentiate weighted means with respect to the radius. Use spherical integration by parts to express the radial derivative. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin

open Filter Topology
open scoped ContDiff
variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
def wt (F : ambientSpace d → ℝ) (r : ℝ) (x : unitSphere d) := Real.exp (F (r • x.val))
def dr (F : ambientSpace d → ℝ) (r : ℝ) (x : unitSphere d) :=
  wt F r x * fderiv ℝ F (r • x.val) x.val
def momentR (F : ambientSpace d → ℝ) (u : unitSphere d → Y) (r : ℝ) := ∫ x, wt F r x • u x ∂sigma d
def velocity (F : ambientSpace d → ℝ) (u : unitSphere d → Y) (r : ℝ) := ∫ x, dr F r x • u x ∂sigma d
omit [CompleteSpace Y] in
lemma moment_d {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F)
    {u : unitSphere d → Y} (v : Continuous u) (r : ℝ) :
    HasDerivAt (momentR F u) (velocity F u r) r := by
  let f := fun t x => wt F t x • u x
  let g := fun t x => dr F t x • u x
  have cf (t) : Continuous (f t) := by
    have := h.continuous
    unfold f wt
    fun_prop
  have c : Continuous (fun p : ℝ × unitSphere d => g p.1 p.2) := by
    have := h.continuous
    have D := h.continuous_fderiv (by simp)
    unfold g dr wt
    fun_prop
  have cg : Continuous (g r) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,j⟩ := ((isCompact_Icc (a:=r-1) (b:=r+1)).prod
    (isCompact_univ (X:=unitSphere d))).exists_bound_of_continuousOn c.continuousOn
  have b : ∀ᵐ x ∂sigma d, ∀ t ∈ Icc (r-1) (r+1), ‖g t x‖ ≤ C :=
    ae_of_all _ fun x t ht => j (t,x) ⟨ht,trivial⟩
  have w (x : unitSphere d) (t : ℝ) : HasDerivAt (fun s => f s x) (g t x) t := by
    have e := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const x.val)
    simpa [f,g,wt,dr,Function.comp_def,mul_comm] using e.exp.smul_const (u x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=g) (x₀:=r) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    cg.aestronglyMeasurable b (integrable_const _) (ae_of_all _ fun x t _ => w x t)).2
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}
def radialDensity (F : ambientSpace d → ℝ) (r : ℝ) (y : ambientSpace d) := Real.exp (F (r • y))
lemma projected {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) (x : unitSphere d) (b : ambientSpace d) :
    ⟪tangentGradient (radialDensity F r) x,b⟫ =
    r*(wt F r x * fderiv ℝ F (r • x.val) b - dr F r x*⟪x.val,b⟫) := by
  have e := ((h.differentiable (by simp) (r • x.val)).hasFDerivAt.comp x.val
    ((hasFDerivAt_id (𝕜:=ℝ) x.val).const_smul r)).exp
  have c : DifferentiableAt ℝ (radialDensity F r) x.val := e.differentiableAt
  unfold tangentGradient
  rw [inner_sub_left,real_inner_smul_left,inner_gradient_left c,inner_gradient_left c]
  change fderiv ℝ (fun y => Real.exp ((F ∘ (fun y => r • y)) y)) x.val b -
    fderiv ℝ (fun y => Real.exp ((F ∘ (fun y => r • y)) y)) x.val x.val * _ = _
  erw [e.fderiv]
  simp [dr,wt]
  ring
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped ContDiff RealInnerProductSpace
lemma radial_ibp {d : ℕ} {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) (b : ambientSpace d) :
    (∫ x, r*(wt F r x * fderiv ℝ F (r • x.val) b - dr F r x*⟪x.val,b⟫) ∂sigma d) =
      ∫ x, wt F r x * (d*⟪x.val,b⟫) ∂sigma d := by
  have p : ContDiff ℝ ∞ (radialDensity F r) := by unfold radialDensity; fun_prop
  have w := sphere_ibp b p (contDiff_const (c:=(1:ℝ)))
  have g : ∀ x : unitSphere d, tangentGradient (fun _ => (1:ℝ)) x = 0 := by intro x; simp [tangentGradient,gradient]
  simp only [one_mul,projected h,g,inner_zero_left,sub_zero,mul_one] at w
  exact w
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

lemma no_drop {f : ℝ → ℝ} (c : Continuous f) (height : f 0 = 0)
    (h : ∀ t, 0 < t → f t < 0 → 0 ≤ deriv f t ∧ DifferentiableAt ℝ f t)
    {r : ℝ} (p : 0 ≤ r) : 0 ≤ f r := by
  by_contra! e
  have k := (isCompact_Icc (a:=(0:ℝ)) (b:=r)).inter_right
    (isClosed_le (continuous_const (y:=(0:ℝ))) c)
  obtain ⟨a,ha,w⟩ := k.exists_isMaxOn (show (_ : Set ℝ).Nonempty from
    ⟨0,⟨le_rfl,p⟩,height.ge⟩) continuous_id.continuousOn
  have b : a < r := lt_of_le_of_ne ha.1.2 (by intro l; subst a; exact e.not_ge ha.2)
  have g (t) (ht : t ∈ Ioo a r) : 0 ≤ deriv f t ∧ DifferentiableAt ℝ f t := by
    refine h t (ha.1.1.trans_lt ht.1) (lt_of_not_ge fun u => ?_)
    exact ht.1.not_ge (w ⟨⟨ha.1.1.trans ht.1.le,ht.2.le⟩,u⟩)
  obtain ⟨t,ht,m⟩ := exists_hasDerivAt_eq_slope f (deriv f) b c.continuousOn
    (fun t ht => (g t ht).2.hasDerivAt)
  have l := (g t ht).1
  rw [m] at l
  exact (div_neg_of_neg_of_pos (sub_neg.mpr (e.trans_le ha.2)) (sub_pos.mpr b)).not_ge l

lemma response {y v : ℝ → ℝ} {n C : ℝ} (hn : 2 ≤ n)
    (height : y 0 = 0) (e : ∀ t, HasDerivAt y (v t) t)
    (b : ∀ t, 0 < t → y t ^ 2 ≤ t^2*C)
    (o : ∀ t, 0 < t → t*v t = t^2*C-(n-2)*y t-y t^2)
    {r : ℝ} (p : 0 ≤ r) : 0 ≤ y r ∧ r^2*C ≤ y r*(n+y r) := by
  have c : Continuous y := continuous_iff_continuousAt.mpr fun t => (e t).continuousAt
  have a {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t := by
    refine no_drop c height (fun x hx u => ⟨?_,(e x).differentiableAt⟩) ht
    rw [(e x).deriv]
    apply nonneg_of_mul_nonneg_right _ hx
    linarith only [o x hx,b x hx,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) u.le]
  let F := fun t => y t*(n+y t)-t^2*C
  refine ⟨a p,sub_nonneg.mp (no_drop (f:=F) (by unfold F; fun_prop)
    (by simp [F,height]) ?_ p)⟩
  intro t ht u
  have m := ((e t).mul ((e t).const_add n)).sub (((hasDerivAt_id' t).pow 2).mul_const C)
  refine ⟨?_,m.differentiableAt⟩
  have w : t*deriv F t = 2*y t^2-(n-2+2*y t)*F t := by
    unfold F
    erw [m.deriv]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [congrArg (fun x => (n+2*y t)*x) (o t ht)]
  apply nonneg_of_mul_nonneg_right _ ht
  rw [w]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith [a ht.le]) u.le).trans
    (by positivity))
end Spin
end

end TiltedSphere
