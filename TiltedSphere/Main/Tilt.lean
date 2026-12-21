import TiltedSphere.Analysis.Displacement
import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Integrate the radial estimate and approximate Lipschitz data by smooth extensions. Deduce the logarithmic integral estimate along field segments. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin

open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}
def sqDistR (F G : ambientSpace d → ℝ) (r : ℝ) := ‖avgR F r - avgR G r‖^2
def rateR (F G : ambientSpace d → ℝ) (r : ℝ) :=
  2*⟪avgR F r - avgR G r,velR F r - velR G r⟫
lemma displacement_d {F G : ambientSpace d → ℝ} (f : ContDiff ℝ ∞ F) (g : ContDiff ℝ ∞ G) (r : ℝ) :
    HasDerivAt (sqDistR F G) (rateR F G r) r :=
  ((avg_d f r).sub (avg_d g r)).norm_sq
end Spin
end

section
open MeasureTheory Set

namespace Spin

lemma origin {d : ℕ} (F G : ambientSpace d → ℝ) : sqDistR F G 0 = 0 := by
  have a (P : ambientSpace d → ℝ) : avgR P 0 = ∫ x : unitSphere d, x.val ∂sigma d := by
    simp only [avgR,massR,posR,momentR,wt,zero_smul,smul_eq_mul,mul_one,
      integral_const,probReal_univ,one_mul,integral_smul]
    exact inv_smul_smul₀ (Real.exp_pos _).ne' _
  rw [sqDistR,a,a,sub_self,norm_zero]
  norm_num

lemma radial {n : ℕ} (L : ℝ) (U V : ℝ → ℝ)
    (c : ContinuousOn U (Icc 0 1)) (height : U 0 = 0)
    (e : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt U (V r) r)
    (h : ∀ r ∈ Ioo (0:ℝ) 1, r*V r + n*U r ≤ (n+2)*(r*L/((n:ℝ)+2))^2) :
    U 1 ≤ (L/((n:ℝ)+2))^2 := by
  let a := (L/((n:ℝ)+2))^2
  let F := fun r : ℝ => r^n * (U r-r^2*a)
  have f : ContinuousOn F (Icc 0 1) := by unfold F; fun_prop
  have g : AntitoneOn F (Icc 0 1) := by
    have d (r : ℝ) (hr : r ∈ interior (Icc (0:ℝ) 1)) :
        HasDerivAt F (r^n/r*(r*V r+n*U r-(n+2)*(r*L/((n:ℝ)+2))^2)) r := by
      rw [interior_Icc] at hr
      have u : 0 < r := hr.1
      unfold F
      convert ((hasDerivAt_id' r).pow n).mul
        ((e r hr).sub (((hasDerivAt_id' r).pow 2).mul_const a)) using 1
      cases n with
      | zero => simp [a]; field_simp
      | succ m =>
        simp only [Pi.pow_apply,Pi.sub_apply,Nat.succ_sub_one,pow_succ r m,Nat.cast_succ,mul_one,
          pow_one,a]
        field_simp
        ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) f
    · exact fun r hr => (d r hr).differentiableAt.differentiableWithinAt
    intro r hr
    rw [(d r hr).deriv]
    rw [interior_Icc] at hr
    have u : 0 < r := hr.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h r hr))
  have w := g (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [F,a,height,sub_nonpos] using w

lemma balance {A B U L K t δ R : ℝ} (k : 1 ≤ K) (damp : t^2 ≤ K*(K-1))
    (u : 0 ≤ U) (j : δ^2 ≤ U) (force : A^2 ≤ L^2*(U-δ^2)) (field : B^2 ≤ t^2*U)
    (ode : R ≤ 2*(A-δ*B-K*U)) : R+U ≤ L^2 := by
  have p : 0 < K := by linarith
  have aux : 2*K*A ≤ L^2 + K^2*(U-δ^2) := by
    by_cases h : L = 0
    · have a : A = 0 := by rw [h] at force; nlinarith
      rw [a,h]; nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr j)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h)
    linarith only [sq_nonneg (L^2-K*A),mul_le_mul_of_nonneg_left force (sq_nonneg K)]
  apply le_of_mul_le_mul_left _ p
  linarith only [aux,field,sq_nonneg (K*δ+B),mul_le_mul_of_nonneg_left damp u,
    mul_le_mul_of_nonneg_left ode p.le,mul_le_mul_of_nonneg_right k (sq_nonneg L)]

lemma comparison {n : ℕ} (L : ℝ) (U V : ℝ → ℝ)
    (c : ContinuousOn U (Icc 0 1)) (height : U 0 = 0)
    (e : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt U (V r) r)
    (w : ∀ r ∈ Ioo (0:ℝ) 1, ∃ A B δ K t : ℝ,
      1 ≤ K ∧ t^2 ≤ K*(K-1) ∧ δ^2 ≤ U r ∧
      A^2 ≤ (r*L/((n:ℝ)+2))^2*(U r-δ^2) ∧ B^2 ≤ t^2*U r ∧
      (r*V r-2*U r)/((n:ℝ)+2) ≤ 2*(A-δ*B-K*U r)) :
    U 1 ≤ (L/((n:ℝ)+2))^2 := by
  apply radial L U V c height e
  intro r hr
  obtain ⟨A,B,δ,K,t,k,a,j,f,b,o⟩ := w r hr
  have u := balance k a ((sq_nonneg _).trans j) j f b o
  have p : 0 < (n:ℝ)+2 := by positivity
  rw [← le_sub_iff_add_le,div_le_iff₀ p] at u
  linarith
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

set_option maxHeartbeats 800000 in
lemma difference (a : ambientSpace d) {G : ambientSpace d → ℝ} (g : ContDiff ℝ ∞ G) (r : ℝ) :
    let F := fieldR a + G
    let m := avgR (fieldR a) r
    let y := avgR F r - m
    let n := (d:ℝ)+1
    (r*rateR F (fieldR a) r-2*‖y‖^2)/n =
    2*(r*kick F G r y/n-⟪y,avgR F r⟫*(r*⟪a,y⟫/n)-(1+r*⟪a,m⟫/n)*‖y‖^2) := by
  let F := fieldR a + G
  let m := avgR (fieldR a) r
  let y := avgR F r - m
  have t := tilted_ode a y g r
  have s := field_force a y r
  have h : ⟪y,m⟫ = ⟪y,avgR F r⟫ - ‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← inner_sub_right,
      show avgR F r-y = m by unfold y; abel]
  have e : ⟪a,avgR F r⟫ = ⟪a,y⟫+⟪a,m⟫ := by unfold y; rw [inner_sub_right]; ring
  change r*⟪y,velR F r⟫ + d*⟪y,avgR F r⟫ =
    r*(⟪a,y⟫-⟪y,avgR F r⟫*⟪a,avgR F r⟫+kick F G r y) at t
  change r*⟪y,velR (fieldR a) r⟫ + d*⟪y,m⟫ =
    r*(⟪a,y⟫-⟪y,m⟫*⟪a,m⟫) at s
  rw [h] at s
  rw [e] at t
  dsimp only [rateR]
  rw [inner_sub_right]
  field_simp
  unfold y m F at *
  linarith only [s,t]

set_option maxHeartbeats 1000000 in
lemma smooth_tilt (hd : 0 < d) (a : ambientSpace d) {G : ambientSpace d → ℝ} (g : ContDiff ℝ ∞ G)
    {L : ℝ} (p : 0 ≤ L) (l : ∀ x, ‖fderiv ℝ G x‖ ≤ L) :
    ‖mean a (fun x => G x.val) - mean a 0‖ ≤ L/(d+1) := by
  let F := fieldR a + G
  have f : ContDiff ℝ ∞ (fieldR a) := (innerSL ℝ a).contDiff
  have h : ContDiff ℝ ∞ F := f.add g
  have c : Continuous (sqDistR F (fieldR a)) :=
    continuous_iff_continuousAt.mpr fun r => (displacement_d h f r).continuousAt
  have e : ((d-1:ℕ):ℝ)+2 = d+1 := by rw [Nat.cast_sub hd]; push_cast; ring
  have w := comparison (n:=d-1) L _ _ c.continuousOn (origin F (fieldR a))
    (fun r _ => displacement_d h f r)
  rw [e] at w
  have height : sqDistR F (fieldR a) 1 ≤ (L/((d:ℝ)+1))^2 := by
    apply w
    intro r hr
    let m := avgR (fieldR a) r
    let y := avgR F r - m
    let n := (d:ℝ)+1
    have D := damping hd a hr.1.le
    refine ⟨r*kick F G r y/n,r*⟪a,y⟫/n,⟪y,avgR F r⟫,
      1+r*⟪a,m⟫/n,r*‖a‖/n,D.1,D.2,?_,?_,?_,(difference a g r).le⟩
    · have u := (abs_real_inner_le_norm y (avgR F r)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (avg_norm h.continuous r))
      change _ ≤ ‖y‖^2
      nlinarith [sq_abs ⟪y,avgR F r⟫,abs_nonneg ⟪y,avgR F r⟫]
    · change _ ≤ (r*L/n)^2*(‖y‖^2-_)
      rw [div_pow,mul_pow,div_pow,mul_pow,div_mul_eq_mul_div,mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (kick_bound h.continuous g l r y) (sq_nonneg r)) (sq_nonneg _)
    · change _ ≤ (r*‖a‖/n)^2*‖y‖^2
      have j : ⟪a,y⟫^2 ≤ (‖a‖*‖y‖)^2 := by
        rw [← sq_abs ⟪a,y⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a y) 2
      rw [mul_pow] at j
      rw [div_pow,mul_pow,div_pow,mul_pow,div_mul_eq_mul_div,mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j (sq_nonneg r)) (sq_nonneg _)
  have t : ‖avgR F 1 - avgR (fieldR a) 1‖ ≤ L/((d:ℝ)+1) :=
    le_of_sq_le_sq height (by positivity)
  simpa [mean,avgR,F,fieldR,massR,posR,momentR,wt] using t
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open scoped NNReal
lemma extension {g : unitSphere d → ℝ} {K : ℝ≥0} (h : LipschitzWith K g) :
    ∃ f : ambientSpace d → ℝ, LipschitzWith K f ∧ ∀ x : unitSphere d, f x.val = g x := by
  classical
  let u := fun x : ambientSpace d => if h : x ∈ unitSphere d then g ⟨x,h⟩ else 0
  have e (x : ambientSpace d) (hx : x ∈ unitSphere d) : u x = g ⟨x,hx⟩ := dif_pos hx
  have j : LipschitzOnWith K u (unitSphere d) := by
    intro x hx y hy
    rw [e x hx,e y hy]
    exact h ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨f,l,w⟩ := j.extend_real
  exact ⟨f,l,fun x => (w x.property).symm.trans (e x.val x.property)⟩
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open ContinuousLinearMap
open scoped Convolution NNReal
def moll (φ : ContDiffBump (0:ambientSpace d)) (f : ambientSpace d → ℝ) :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
lemma moll_lip (φ : ContDiffBump (0:ambientSpace d)) {f : ambientSpace d → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K f) : LipschitzWith K (moll φ f) := by
  have c := h.continuous
  have i : ConvolutionExists (φ.normed volume) f (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed
      c.locallyIntegrable
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm_sub,moll,convolution_def,convolution_def,← integral_sub (i x) (i y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have j := (φ.continuous_normed (μ:=volume)).integrable_of_hasCompactSupport
    (μ:=volume) φ.hasCompactSupport_normed
  have a : (∫ t, φ.normed volume t * ((K:ℝ)*dist x y)) = (K:ℝ)*dist x y := by
    rw [integral_mul_const,φ.integral_normed,one_mul]
  refine le_trans ?_ a.le
  apply integral_mono ((i x).sub (i y)).norm (j.mul_const _)
  intro t
  simp only [Pi.sub_apply,lsmul_apply,smul_eq_mul,← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (φ.nonneg_normed (μ:=volume) t)]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed (μ:=volume) t)
  simpa only [Real.dist_eq,dist_sub_right] using h.dist_le_mul (x-t) (y-t)
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open Filter Topology
open scoped NNReal
lemma approx_tilt {g : unitSphere d → ℝ} {K : ℝ≥0} (h : LipschitzWith K g) :
    ∃ G : ℕ → ambientSpace d → ℝ, (∀ i, ContDiff ℝ ∞ (G i)) ∧
      (∀ i x, ‖fderiv ℝ (G i) x‖ ≤ K) ∧ (∀ i (x : unitSphere d), G i x.val ≤ g x+K) ∧
      ∀ x : unitSphere d, Tendsto (fun i => G i x.val) atTop (𝓝 (g x)) := by
  obtain ⟨f,l,e⟩ := extension h
  let φ : ℕ → ContDiffBump (0:ambientSpace d) := fun i =>
    ⟨(1/((i:ℝ)+1))/2,1/((i:ℝ)+1),by positivity,by
      have : 0 < 1/((i:ℝ)+1) := by positivity
      linarith⟩
  refine ⟨fun i => moll (φ i) f,?_,?_,?_,?_⟩
  · intro i
    exact (φ i).hasCompactSupport_normed.contDiff_convolution_left _
      (φ i).contDiff_normed l.continuous.locallyIntegrable
  · exact fun i x => norm_fderiv_le_of_lipschitz ℝ (moll_lip (φ i) l)
  · intro i x
    have m : dist (moll (φ i) f x.val) (f x.val) ≤ K := by
      apply ContDiffBump.dist_normed_convolution_le l.continuous.aestronglyMeasurable
      intro y hy
      have b : dist y x.val < 1/((i:ℝ)+1) := hy
      exact (l.dist_le_mul _ _).trans (mul_le_of_le_one_right K.coe_nonneg
        (b.le.trans ((div_le_iff₀ (by positivity)).mpr (by simp))))
    rw [e x,Real.dist_eq] at m
    linarith [le_abs_self (moll (φ i) f x.val - g x)]
  · intro x
    rw [← e x]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (φ:=φ) (μ:=volume)
      tendsto_one_div_add_atTop_nhds_zero_nat l.continuous x.val
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open Filter Topology
lemma mean_limit (a : ambientSpace d) {g : unitSphere d → ℝ} (h : Continuous g)
    {u : ℕ → unitSphere d → ℝ} (c : ∀ i, Continuous (u i)) (C : ℝ)
    (b : ∀ i x, u i x ≤ g x+C) (e : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => mean a (u i)) atTop (𝓝 (mean a g)) := by
  let w := fun (f : unitSphere d → ℝ) (x : unitSphere d) => Real.exp (⟪a,x.val⟫+f x)
  let m := fun x => w g x * Real.exp C
  have f (v : unitSphere d → ℝ) (l : Continuous v) : Continuous (w v) := by unfold w; fun_prop
  have j := cont_int ((f g h).mul (continuous_const (y:=Real.exp C)))
  have p := integral_pos_of_integrable_nonneg_nonzero (f g h) (cont_int (f g h))
    (fun x => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  have k (i) (x) : ‖w (u i) x‖ ≤ m x := by
    unfold m w
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp]
    linarith [b i x]
  have t (x) : Tendsto (fun i => w (u i) x) atTop (𝓝 (w g x)) :=
    (tendsto_const_nhds.add (e x)).rexp
  have height := tendsto_integral_of_dominated_convergence (μ:=sigma d) (F:=fun i => w (u i))
    m (fun i => (f _ (c i)).aestronglyMeasurable) j (fun i => ae_of_all _ (k i))
    (ae_of_all _ t)
  have v : Tendsto (fun i => ∫ x, w (u i) x • x.val ∂sigma d) atTop
      (𝓝 (∫ x, w g x • x.val ∂sigma d)) := by
    apply tendsto_integral_of_dominated_convergence m
    · exact fun i => ((f _ (c i)).smul continuous_subtype_val).aestronglyMeasurable
    · exact j
    · exact fun i => ae_of_all _ fun x => by simpa [norm_smul,norm_val_eq_one] using k i x
    exact ae_of_all _ fun x => (t x).smul tendsto_const_nhds
  exact (height.inv₀ p.ne').smul v
end Spin
end

section
open MeasureTheory Set

namespace Spin

lemma large_tilt {d : ℕ} (a : ambientSpace d) {g : unitSphere d → ℝ} (c : Continuous g)
    {L : ℝ} (h : 2*((d:ℝ)+1) ≤ L) : ‖mean a g - mean a 0‖ ≤ L/(d+1) := by
  refine (norm_sub_le _ _).trans ?_
  have t : ‖mean a 0‖ ≤ 1 := mean_norm a continuous_const
  have b : 2 ≤ L/((d:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr h
  linarith [mean_norm a c]
end Spin
end

section
open MeasureTheory Set

namespace Spin

open Filter Topology
open scoped RealInnerProductSpace
def logMass {d : ℕ} (a : ambientSpace d) (g : unitSphere d → ℝ) :=
  Real.log (∫ x, Real.exp (⟪a,x.val⟫+g x) ∂sigma d)
lemma log_mean {d : ℕ} (a b : ambientSpace d) {g : unitSphere d → ℝ} (c : Continuous g) (t : ℝ) :
    HasDerivAt (fun r : ℝ => logMass (a+r • b) g) ⟪b,mean (a+t • b) g⟫ t := by
  let F := fun (r : ℝ) (x : unitSphere d) => Real.exp (⟪a+r • b,x.val⟫+g x)
  let D := fun (r : ℝ) (x : unitSphere d) => F r x*⟪b,x.val⟫
  have f (r) : Continuous (F r) := by unfold F; fun_prop
  have l : Continuous (fun p : ℝ × unitSphere d => D p.1 p.2) := by unfold D F; fun_prop
  obtain ⟨C,h⟩ := ((isCompact_Icc (a:=t-1) (b:=t+1)).prod
    (isCompact_univ (X:=unitSphere d))).exists_bound_of_continuousOn l.continuousOn
  have v : ∀ᵐ x ∂sigma d, ∀ r ∈ Icc (t-1) (t+1), ‖D r x‖ ≤ C :=
    ae_of_all _ fun x r hr => h (r,x) ⟨hr,trivial⟩
  have w (x : unitSphere d) (r : ℝ) : HasDerivAt (fun u => F u x) (D r x) r := by
    simp only [D,F,inner_add_left,real_inner_smul_left]
    simpa using ((((hasDerivAt_id' r).mul_const ⟪b,x.val⟫).const_add
      ⟪a,x.val⟫).add_const (g x)).exp
  have hD : Continuous (D t) := by unfold D F; fun_prop
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=t) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (f r).aestronglyMeasurable) (cont_int (f t))
    hD.aestronglyMeasurable v (integrable_const _) (ae_of_all _ fun x r _ => w x r)).2
  have p := integral_pos_of_integrable_nonneg_nonzero (f t) (cont_int (f t))
    (fun x => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  have i : Integrable (fun x : unitSphere d => F t x • x.val) (sigma d) :=
    ((f t).smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  convert e.log p.ne' using 1
  unfold mean
  rw [real_inner_smul_right,← integral_inner (𝕜:=ℝ) i]
  simp only [real_inner_smul_right,D,F,div_eq_inv_mul]
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped RealInnerProductSpace
lemma log_segment {d : ℕ} (a c : ambientSpace d) {g : unitSphere d → ℝ} (u : Continuous g) {L : ℝ}
    (m : ∀ r ∈ Ioo (0:ℝ) 1, ‖mean (c+r • (a-c)) g - mean (c+r • (a-c)) 0‖ ≤ L) :
    |logTilt a g - logTilt c g| ≤ L*‖a-c‖ := by
  let F := fun r : ℝ => logMass (c+r • (a-c)) g - logMass (c+r • (a-c)) 0
  have e (r : ℝ) : HasDerivAt F
      ⟪a-c,mean (c+r • (a-c)) g - mean (c+r • (a-c)) 0⟫ r := by
    rw [inner_sub_right]
    exact (log_mean c (a-c) u r).sub (log_mean c (a-c) continuous_const r)
  obtain ⟨r,hr,w⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one
    (fun x _ => (e x).continuousAt.continuousWithinAt) (fun x _ => e x)
  have height (b : ambientSpace d) : logTilt b g = logMass b g - logMass b 0 := by
    have p (f : unitSphere d → ℝ) (h : Continuous f) :
        0 < ∫ x, Real.exp (⟪b,x.val⟫+f x) ∂sigma d := by
      have l : Continuous (fun x : unitSphere d => Real.exp (⟪b,x.val⟫+f x)) := by fun_prop
      exact integral_pos_of_integrable_nonneg_nonzero l (cont_int l)
        (fun _ => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
    simpa [logTilt,logMass] using Real.log_div (p g u).ne' (p 0 continuous_const).ne'
  simp only [F,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,div_one] at w
  rw [height a,height c,← w,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (m r hr) (norm_nonneg _))

lemma log_bound {d : ℕ} (a c : ambientSpace d) {g : unitSphere d → ℝ} (u : Continuous g) {L : ℝ}
    (m : ∀ b : ambientSpace d, ‖mean b g - mean b 0‖ ≤ L/(d+1)) :
    |logTilt a g - logTilt c g| ≤ L/(d+1)*‖a-c‖ :=
  log_segment a c u (fun _ _ => m _)
end Spin
end

section
open MeasureTheory Set

namespace Spin

def smallTilt (d : ℕ) :=
  ∀ (g : unitSphere d → ℝ) (L : ℝ), 0 ≤ L → L < 2*((d:ℝ)+1) →
    (∀ s t, |g s - g t| ≤ L * dist s t) →
    ∀ a : ambientSpace d, ‖mean a g - mean a 0‖ ≤ L/(d+1)
lemma tilt_iff (d : ℕ) : tiltStatement d ↔ smallTilt d := by
  constructor
  · intro h g L p _ u a
    exact (h g L p u a a).1
  intro h g L p u a c
  have l : LipschitzWith ⟨L,p⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using u x y
  have m (b : ambientSpace d) : ‖mean b g - mean b 0‖ ≤ L/(d+1) := by
    rcases lt_or_ge L (2*((d:ℝ)+1)) with j|j
    · exact h g L p j u b
    exact large_tilt b l.continuous j
  exact ⟨m a,log_bound a c l.continuous m⟩
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open Filter Topology
theorem mean_tilt (hd : 0 < d) : smallTilt d := by
  intro g L p _ u a
  have h : LipschitzWith ⟨L,p⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using u x y
  obtain ⟨G,c,l,b,e⟩ := approx_tilt h
  have t := mean_limit a h.continuous (u:=fun i x => G i x.val)
    (fun i => (c i).continuous.comp continuous_subtype_val) L b e
  exact le_of_tendsto (t.sub_const (mean a 0)).norm
    (Eventually.of_forall fun i => smooth_tilt hd a (c i) p (l i))
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

theorem tilt (hd : 0 < d) : tiltStatement d :=
  (tilt_iff d).mpr (mean_tilt hd)
end Spin
end

end TiltedSphere
