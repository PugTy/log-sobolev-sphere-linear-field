import TiltedSphere.Analysis.Slices
import TiltedSphere.Analysis.Iteration
import TiltedSphere.Main.TheoremOne

/-! Evaluate the field norm of an equal-coupling system. Estimate its second moment by testing linear observables. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

def total (x : Fin N → ambientSpace d) := ∑ i, x i
def mag (x : configuration d N) := total (embedX x)
def restMag (i : Fin N) (x : configuration d N) := mag x-(x i).val
def ferro (t : ℝ) (x : configuration d N) := t/2*‖mag x‖^2
def localMag (t : ℝ) (i : Fin N) (x : configuration d N) := t • restMag i x
lemma mag_update (i : Fin N) (x : configuration d N) (s : unitSphere d) :
    mag (update x i s) = restMag i x+s.val := by
  unfold restMag mag total embedX
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),update_self,
    ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact congrArg (· + s.val) (Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (Finset.mem_erase.mp hj).1])

lemma mag_fields (t : ℝ) : fields (ferro (d:=d) (N:=N) t) (localMag t) := by
  intro i x s
  have e : mag x = restMag i x+(x i).val := by simp [restMag]
  unfold ferro localMag
  rw [mag_update,e,norm_add_sq_real,norm_add_sq_real,norm_val_eq_one,norm_val_eq_one,
    real_inner_smul_left,inner_sub_right]
  ring

def totalCoord (k : Fin (d+1)) (x : Fin N → ambientSpace d) := total x k
lemma mag_center (t : ℝ) (k : Fin (d+1)) :
    (∫ x : configuration d N, mag x k ∂gibbs (ferro t)) = 0 := by
  let R := LinearIsometryEquiv.neg ℝ (E:=ambientSpace d)
  let A := fun x : configuration d N => fun i => act R (x i)
  have m : (base d N).map A = base d N := by
    have e := (sigma_invariant R).map_eq
    letI : SigmaFinite ((sigma d).map (act R)) := by rw [e]; infer_instance
    unfold A base
    rw [Measure.pi_map_pi (f:=fun _ => act R)
      (fun _ => (act_cont R).measurable.aemeasurable)]
    simp_rw [e]
  have height (x : configuration d N) : mag (A x) = -mag x := by
    simp [mag,total,embedX,A,act,R]
  let F := fun x : configuration d N => Real.exp (ferro t x)*mag x k
  have c : Continuous F := by unfold F ferro mag total embedX; fun_prop
  have a : Continuous A := continuous_pi fun i => (act_cont R).comp (continuous_apply i)
  have h := integral_map (μ:=base d N) a.measurable.aemeasurable c.aestronglyMeasurable
  rw [m] at h
  have e (x) : F (A x) = -F x := by simp [F,ferro,height]
  simp_rw [e,integral_neg] at h
  have w : (∫ x, F x ∂base d N) = 0 := by linarith
  rw [gibbs_int (field_continuous (mag_fields t)),w,zero_div]

lemma mag_derivative (x : configuration d N) (i : Fin N) :
    HasFDerivAt (total ∘ update (embedX x) i) (ContinuousLinearMap.id ℝ (ambientSpace d)) (x i).val := by
  have e : total ∘ update (embedX x) i = fun y => restMag i x+y := by
    funext y
    change (∑ j, update (embedX x) i y j) = (∑ j, embedX x j)-(x i).val+y
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),update_self,
      show (x i).val = embedX x i from rfl,← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact congrArg (· + y) (Finset.sum_congr rfl fun j hj => update_of_ne
      (Finset.mem_erase.mp hj).1 _ _)
  rw [e]
  exact (hasFDerivAt_id _).const_add _

lemma proj_energy (F : (Fin N → ambientSpace d) → ℝ) (i : Fin N) (x : configuration d N) :
    let v := gradient (F ∘ update (embedX x) i) (x i).val
    siteEnergy F i x = ‖v‖^2-⟪v,(x i).val⟫^2 := by
  dsimp only [siteEnergy,tangentGradient]
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,norm_val_eq_one,
    mul_one,sq_abs]
  ring

lemma mag_trace (x : configuration d N) (i : Fin N) :
    ∑ k : Fin (d+1), siteEnergy (totalCoord k) i x = d := by
  have e (k : Fin (d+1)) : siteEnergy (totalCoord k) i x = 1-((x i).val k)^2 := by
    let L := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin (d+1)) k
    have j := L.hasFDerivAt.comp (x i).val (mag_derivative x i)
    have m : gradient (totalCoord k ∘ update (embedX x) i) (x i).val = (basisSite k).val := by
      apply ext_inner_right ℝ
      intro v
      change ⟪gradient (L ∘ total ∘ update (embedX x) i) (x i).val,v⟫ = _
      rw [inner_gradient_left j.differentiableAt,j.fderiv]
      simp [basisSite,EuclideanSpace.inner_single_left,L]
    rw [proj_energy]
    simp [m,basisSite,EuclideanSpace.inner_single_left]
  have h : ∑ k, ((x i).val k)^2 = 1 := by
    simpa [Real.norm_eq_abs,norm_val_eq_one] using (EuclideanSpace.norm_sq_eq (x i).val).symm
  simp_rw [e,Finset.sum_sub_distrib,h]
  simp

def totalSq (v : Fin N → ambientSpace d) := ‖total v‖^2
def magSq (x : configuration d N) := ‖mag x‖^2
lemma fourth_energy (x : configuration d N) (i : Fin N) :
    siteEnergy totalSq i x ≤ 4*magSq x := by
  let G := total ∘ update (embedX x) i
  have j := (mag_derivative x i).norm_sq
  have e : G (x i).val = mag x := by
    unfold G mag
    rw [comp_apply,show update (embedX x) i (x i).val = embedX x from update_eq_self _ _]
  have m : gradient (totalSq ∘ update (embedX x) i) (x i).val = (2:ℝ) • mag x := by
    apply ext_inner_right ℝ
    intro v
    change ⟪gradient (fun y => ‖G y‖^2) (x i).val,v⟫ = _
    rw [inner_gradient_left j.differentiableAt,j.fderiv,real_inner_smul_left,← e]
    simp [G,two_smul]
    ring
  rw [proj_energy]
  rw [m,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold magSq
  nlinarith [sq_nonneg ⟪(2:ℝ) • mag x,(x i).val⟫]

lemma mag_regular (d N : ℕ) :
    ContDiff ℝ ∞ (total (d:=d) (N:=N)) ∧ Continuous (magSq (d:=d) (N:=N)) := by
  constructor
  · unfold total; fun_prop
  unfold magSq mag total embedX
  fun_prop

lemma entropy_curve {x m B : ℝ} (p : 0 < x) (q : 0 < m) (a : x ≤ B) (b : m ≤ B) :
    (x-m)^2 ≤ 2*B*(xlog x-xlog m-(1+Real.log m)*(x-m)) := by
  let F := fun t => 2*B*(xlog t-xlog m-(1+Real.log m)*(t-m))-(t-m)^2
  have height : F m = 0 := by simp [F]
  have D (t : ℝ) (h : 0 < t) :
      HasDerivAt F (2*(B*(Real.log t-Real.log m)-(t-m))) t := by
    have e := hasDerivAt_id' t
    have v := e.sub_const m
    unfold F xlog
    convert (((((e.mul (e.log h.ne')).sub_const (m*Real.log m)).sub
      (v.const_mul (1+Real.log m))).const_mul (2*B)).sub (v.pow 2)) using 1
    simp
    field_simp
    ring
  have l {u v : ℝ} (j : 0 < u) (k : u ≤ v) (r : v ≤ B) :
      v-u ≤ B*(Real.log v-Real.log u) := by
    have w := Real.log_le_sub_one_of_pos (div_pos j (j.trans_le k))
    rw [Real.log_div j.ne' (j.trans_le k).ne'] at w
    apply le_trans _ (mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (Real.log_le_log j k)))
    have y := mul_le_mul_of_nonneg_right w (j.trans_le k).le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (j.trans_le k).ne'] at y
    linarith
  suffices w : 0 ≤ F x from sub_nonneg.mp w
  rcases lt_trichotomy x m with h|h|h
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F _ h
      (fun t ht => (D t (p.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => D t (p.trans ht.1))
    have w := l (p.trans ht.1) ht.2.le b
    rw [eq_div_iff (sub_pos.mpr h).ne',height] at e
    nlinarith [mul_le_mul_of_nonneg_right w (sub_pos.mpr h).le]
  · exact h.symm ▸ height.ge
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F _ h
    (fun t ht => (D t (q.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => D t (q.trans ht.1))
  have w := l q ht.1.le (ht.2.le.trans a)
  rw [eq_div_iff (sub_pos.mpr h).ne',height] at e
  nlinarith [mul_le_mul_of_nonneg_right w (sub_pos.mpr h).le]

def varX (μ : Measure (configuration d N)) (f : configuration d N → ℝ) :=
  ∫ x, (f x-(∫ y, f y ∂μ))^2 ∂μ
lemma var_entropy [IsProbabilityMeasure μ] (p : good f) {B : ℝ} (a : ∀ x, f x ≤ B) :
    varX μ f ≤ 2*B*prodEnt μ f := by
  let m := ∫ x, f x ∂μ
  have k {v : configuration d N → ℝ} (j : Continuous v) : Integrable v μ :=
    j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w : m ≤ B := by simpa [m] using integral_mono (k p.1) (integrable_const B) a
  have j := k (show Continuous (xlog ∘ f) from Real.continuous_mul_log.comp p.1)
  have h := (k p.1).sub (integrable_const m)
  have y := (j.sub (integrable_const (xlog m))).sub (h.const_mul (1+Real.log m))
  have l := integral_mono (k ((p.1.sub (continuous_const (y:=m))).pow 2)) (y.const_mul (2*B))
    (fun x => entropy_curve (p.2 x) (spin_mass_pos (μ:=μ) p) (a x) w)
  rw [integral_const_mul] at l
  erw [integral_sub (j.sub (integrable_const (xlog m))) (h.const_mul _),
    integral_sub j (integrable_const _),integral_const_mul (1+Real.log m),
    integral_sub (k p.1) (integrable_const _)] at l
  simpa [m,varX,prodEnt,xlog] using l

lemma var_two [IsProbabilityMeasure μ] (p : Continuous f) (C : ℝ) :
    8*C^2*varX μ f ≤ varX μ (fun x => (C+f x)^2)+varX μ (fun x => (C-f x)^2) := by
  let a := fun x => (C+f x)^2
  let b := fun x => (C-f x)^2
  have k {v : configuration d N → ℝ} (j : Continuous v) : Integrable v μ :=
    j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have A : Continuous a := by unfold a; fun_prop
  have B : Continuous b := by unfold b; fun_prop
  have e : (∫ x, a x ∂μ)-(∫ x, b x ∂μ) = 4*C*(∫ x, f x ∂μ) := by
    rw [← integral_sub (k A) (k B),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp [a,b]; ring)
  have h {v : configuration d N → ℝ} (j : Continuous v) :=
    k ((j.sub (continuous_const (y:=∫ x, v x ∂μ))).pow 2)
  change _ ≤ varX μ a + varX μ b
  unfold varX
  rw [← integral_const_mul,← integral_add (h A) (h B)]
  apply integral_mono ((h p).const_mul _) ((h A).add (h B))
  intro x
  let u := a x-(∫ y, a y ∂μ)
  let v := b x-(∫ y, b y ∂μ)
  have j : u-v = 4*C*(f x-(∫ y, f y ∂μ)) := by
    unfold u v
    linarith only [e,show a x-b x = 4*C*f x by unfold a b; ring]
  change _ ≤ u^2+v^2
  nlinarith only [congrArg (fun t : ℝ => t^2) j,sq_nonneg (u+v)]
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

variable {F : (Fin N → ambientSpace d) → ℝ}

def energyX (μ : Measure (configuration d N)) (F : (Fin N → ambientSpace d) → ℝ) :=
  ∫ x, ∑ i, siteEnergy F i x ∂μ
lemma offset_energy (μ : Measure (configuration d N)) (F : (Fin N → ambientSpace d) → ℝ) (C : ℝ) :
    energyX μ (fun x => C+F x) = energyX μ F ∧
    energyX μ (fun x => C-F x) = energyX μ F := by
  constructor <;> unfold energyX <;> apply integral_congr_ae <;> filter_upwards with x <;>
    apply Finset.sum_congr rfl <;> intro i hi
  · simp [siteEnergy,tangentGradient,gradient,Function.comp_def,fderiv_const_add]
  simp only [siteEnergy,tangentGradient,gradient,Function.comp_def,fderiv_const_sub,map_neg,inner_neg_left,neg_smul,neg_sub_neg,norm_sub_rev]

lemma two_bound (u : Continuous U) {r : ℝ} (p : 0 < r) (s : spinLSI U r)
    (c : ContDiff ℝ ∞ F) {K C : ℝ} (a : ∀ x : configuration d N, |F (embedX x)| ≤ K) (l : K < C) :
    C^2*(r*varX (gibbs U) (F ∘ embedX)) ≤ (C+K)^2*energyX (gibbs U) F := by
  letI := gibbs_prob u
  let M := gibbs U
  have j : Continuous (F ∘ embedX) := c.continuous.comp (by unfold embedX; fun_prop)
  have w (G : (Fin N → ambientSpace d) → ℝ) (g : ContDiff ℝ ∞ G)
      (b : ∀ x : configuration d N, 0 < G (embedX x) ∧ G (embedX x) ≤ C+K)
      (e : energyX M G = energyX M F) :
      r*varX M (sqX G) ≤ 4*(C+K)^2*energyX M F := by
    obtain ⟨_,m⟩ := sq_lip g
    have q : good (sqX G) := ⟨m.continuous,fun x => pow_pos (b x).1 2⟩
    have y := var_entropy (μ:=M) q (fun x => pow_le_pow_left₀ (b x).1.le (b x).2 2)
    have height : r*prodEnt M (sqX G) ≤ 2*energyX M G := s G g
    rw [e] at height
    linarith only [mul_le_mul_of_nonneg_left y p.le,
      mul_le_mul_of_nonneg_left height (sq_nonneg (C+K))]
  have e := offset_energy M F C
  have v := w (fun x => C+F x) (contDiff_const.add c)
    (fun x => by dsimp; constructor <;> linarith [(abs_le.mp (a x)).1,(abs_le.mp (a x)).2]) e.1
  have t := w (fun x => C-F x) (contDiff_const.sub c)
    (fun x => by dsimp; constructor <;> linarith [(abs_le.mp (a x)).1,(abs_le.mp (a x)).2]) e.2
  have h := mul_le_mul_of_nonneg_left (var_two (μ:=M) j C) p.le
  unfold sqX at t v
  simp only [comp_apply,M] at h t v ⊢
  linarith only [h,t,v]
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

open Filter Topology
variable {F : (Fin N → ambientSpace d) → ℝ}

lemma spin_poincare (u : Continuous U) {r : ℝ} (p : 0 < r) (s : spinLSI U r)
    (c : ContDiff ℝ ∞ F) :
    r*varX (gibbs U) (F ∘ embedX) ≤ energyX (gibbs U) F := by
  have j : Continuous (F ∘ embedX (d:=d) (N:=N)) := c.continuous.comp (by unfold embedX; fun_prop)
  obtain ⟨K,h⟩ := isCompact_univ.exists_bound_of_continuousOn j.continuousOn
  have a (x : configuration d N) : |F (embedX x)| ≤ K := by simpa using h x (mem_univ x)
  let Y := energyX (gibbs U) F
  have b : Continuous (fun t : ℝ => (1+K*t)^2*Y) := by fun_prop
  have e : Continuous (fun t : ℝ => K*t) := by fun_prop
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), K*t < 1 :=
    (e.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually (gt_mem_nhds (by simp))
  suffices height : r*varX (gibbs U) (F ∘ embedX) ≤ (1+K*0)^2*Y by simpa [Y] using height
  apply ge_of_tendsto (b.continuousWithinAt (s:=Ioi 0) (x:=0))
  filter_upwards [w,self_mem_nhdsWithin] with t ht pt
  have q : 0 < t := pt
  have m := two_bound u p s c a ((lt_div_iff₀ q).mpr ht)
  convert mul_le_mul_of_nonneg_left m (sq_nonneg t) using 1 <;> try unfold Y
  all_goals field_simp
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

def secondMagnetization (t : ℝ) (d N : ℕ) := ∫ x : configuration d N, magSq x ∂gibbs (ferro t)
def fourthMagnetization (t : ℝ) (d N : ℕ) := ∫ x : configuration d N, (magSq x)^2 ∂gibbs (ferro t)
lemma mag_second {t r : ℝ} (p : 0 < r) (s : spinLSI (ferro (d:=d) (N:=N) t) r) :
    r*secondMagnetization t d N ≤ N*(d:ℝ) := by
  let M := gibbs (ferro (d:=d) (N:=N) t)
  have u := field_continuous (mag_fields (d:=d) (N:=N) t)
  letI : IsProbabilityMeasure M := gibbs_prob u
  have I {f : configuration d N → ℝ} (h : Continuous f) : Integrable f M :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c (k : Fin (d+1)) : ContDiff ℝ ∞ (totalCoord (N:=N) k) :=
    (EuclideanSpace.proj (𝕜:=ℝ) k).contDiff.comp (mag_regular d N).1
  have a (k : Fin (d+1)) :
      r*(∫ x, (mag x k)^2 ∂M) ≤ ∫ x, ∑ i, siteEnergy (totalCoord k) i x ∂M := by
    have j := spin_poincare u p s (c k)
    simpa [varX,energyX,totalCoord,mag,M,show (∫ x : configuration d N, total (embedX x) k
      ∂gibbs (ferro t)) = 0 from mag_center t k] using j
  have j := Finset.sum_le_sum (s:=Finset.univ) fun k _ => a k
  rw [← Finset.mul_sum,← integral_finset_sum _ (fun k _ => I (by
      unfold mag total embedX; fun_prop)),← integral_finset_sum _ (fun k _ =>
        I (continuous_finset_sum _ fun i _ => energy_c (c k) i))] at j
  have e (x : configuration d N) : ∑ k, (mag x k)^2 = magSq x := by
    simpa [Real.norm_eq_abs,magSq] using (EuclideanSpace.norm_sq_eq (mag x)).symm
  have h (x : configuration d N) : (∑ k : Fin (d+1), ∑ i, siteEnergy (totalCoord k) i x) = N*(d:ℝ) := by
    rw [Finset.sum_comm]; simp [mag_trace]
  simp_rw [e,h] at j
  simpa only [integral_const,probReal_univ,one_smul] using j
end Spin
end

end TiltedSphere
