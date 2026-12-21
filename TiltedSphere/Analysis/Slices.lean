import TiltedSphere.Analysis.Influence
import TiltedSphere.Analysis.Conditional
import TiltedSphere.Analysis.Iteration
import TiltedSphere.Main.Factorization
import TiltedSphere.Main.TheoremOne

/-! Apply the one-spin inequality on conditional slices. Extend the entropy estimate to squares of smooth functions. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

open Submodule
lemma field_rotation (a : ambientSpace d) :
    ∃ R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d, ∀ s : unitSphere d, ⟪a,(act R s).val⟫ = ‖a‖*height s := by
  obtain ⟨y,e⟩ : ∃ y : unitSphere d, a = ‖a‖ • y.val := by
    by_cases h : a = 0
    · exact ⟨pole d,by simp [h]⟩
    have p := norm_pos_iff.mpr h
    refine ⟨⟨‖a‖⁻¹ • a,Metric.mem_sphere.mpr ?_⟩,?_⟩
    · rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
        inv_mul_cancel₀ p.ne']
    exact (smul_inv_smul₀ p.ne' a).symm
  let R := (ℝ ∙ ((pole d).val-y.val))ᗮ.reflection
  have j : R (pole d).val = y.val := reflection_sub (by simp)
  refine ⟨R,fun s => ?_⟩
  change ⟪a,R s.val⟫ = _
  calc
    _ = ⟪‖a‖ • R (pole d).val,R s.val⟫ := by rw [j,← e]
    _ = _ := by rw [real_inner_smul_left,R.inner_map_map]; exact congrArg _ (pole_height s)
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma slice_law {h : Fin N → configuration d N → ambientSpace d} (a : fields U h) (i : Fin N) (x : configuration d N) :
    ∃ R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d, ∀ g : configuration d N → ℝ, conditional U g i x =
      ∫ s, g (update x i (act R s)) ∂tiltedLaw d ‖h i x‖ := by
  obtain ⟨R,j⟩ := field_rotation (h i x)
  let c := U x-⟪h i x,(x i).val⟫
  have e (s : unitSphere d) : Real.exp (U (update x i (act R s))) =
      Real.exp c * Real.exp (‖h i x‖*height s) := by
    have m := a i x (act R s)
    rw [inner_sub_right,j] at m
    rw [← Real.exp_add]
    unfold c
    congr 1
    linarith
  refine ⟨R,fun g => ?_⟩
  unfold conditional
  rw [← int_act R (fun y => Real.exp (U (update x i y))*g (update x i y)),
    ← int_act R (fun y => Real.exp (U (update x i y))),integral_tilted_law]
  simp_rw [e,mul_assoc,div_mul_eq_mul_div]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos c).ne',
    integral_div]
  rfl

def embedX (x : configuration d N) := fun i => (x i).val
def sqX (F : (Fin N → ambientSpace d) → ℝ) (x : configuration d N) := F (embedX x)^2
def siteEnergy (F : (Fin N → ambientSpace d) → ℝ) (i : Fin N) (x : configuration d N) :=
  ‖tangentGradient (F ∘ update (embedX x) i) (x i)‖^2
variable {F : (Fin N → ambientSpace d) → ℝ}

lemma energy_c (c : ContDiff ℝ ∞ F) (i : Fin N) : Continuous (siteEnergy F i) := by
  let T := fderiv ℝ (update (0 : Fin N → ambientSpace d) i) 0
  have e (x : configuration d N) : fderiv ℝ (F ∘ update (embedX x) i) (x i).val =
      (fderiv ℝ F (embedX x)).comp T := by
    rw [fderiv_comp _ (c.differentiable (by simp) _)
      ((contDiff_update ∞ _ _).differentiable (by simp) _)]
    unfold T
    rw [fderiv_update,fderiv_update,show update (embedX x) i (x i).val = embedX x from
      update_eq_self i (embedX x)]
  have l : Continuous (embedX (d:=d) (N:=N)) := by unfold embedX; fun_prop
  have j : Continuous (fun x : configuration d N => gradient (F ∘ update (embedX x) i) (x i).val) := by
    simp only [gradient,e]
    exact (InnerProductSpace.toDual ℝ (ambientSpace d)).symm.continuous.comp
      (((c.continuous_fderiv (by simp)).comp l).clm_comp continuous_const)
  have m : Continuous (fun x : configuration d N => (x i).val) := by fun_prop
  exact (j.sub ((j.inner m).smul m)).norm.pow 2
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

lemma sq_lip (c : ContDiff ℝ ∞ F) : ∃ L, LipschitzWith L (sqX F) := by
  obtain ⟨K,h⟩ := (c.pow 2).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Fin N → ambientSpace d) 1) (isCompact_closedBall _ _)
  have m (x : configuration d N) : embedX x ∈ Metric.closedBall (0 : Fin N → ambientSpace d) 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    simp [embedX]
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (h.dist_le_mul _ (m x) _ (m y)).trans
  exact mul_le_mul_of_nonneg_left ((dist_pi_le_iff dist_nonneg).mpr
    (fun i => dist_le_pi_dist x y i)) K.coe_nonneg
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma cond_c (u : Continuous U) (p : Continuous f) (i : Fin N) :
    Continuous (conditional U f i) :=
  (fiber_c (u.rexp.mul p) i).div (fiber_c u.rexp i)
    (fun x => (fiber_pos (f:=fun y => Real.exp (U y)) ⟨u.rexp,fun _ => Real.exp_pos _⟩ i x).ne')

lemma cond_int (u : Continuous U) (p : Continuous f) (i : Fin N) :
    (∫ x, conditional U f i x ∂gibbs U) = ∫ x, f x ∂gibbs U := by
  have a : good (fun x => Real.exp (U x)) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  rw [gibbs_int u,gibbs_int u,← fiber_int (a.1.mul (cond_c u p i)) i,
    ← fiber_int (a.1.mul p) i]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [fiber,cond_fix]
  rw [integral_mul_const]
  unfold conditional
  erw [mul_div_cancel₀ _ (fiber_pos a i x).ne']

def xlog (v : ℝ) := v*Real.log v
lemma average_site (u : Continuous U) (p : Continuous f) (q : Continuous g) (i : Fin N)
    (l : ∀ x, (d:ℝ)*(conditional U (xlog ∘ f) i x-xlog (conditional U f i x))
      ≤ 2*conditional U g i x) :
    (d:ℝ)*(prodEnt (gibbs U) f-prodEnt (gibbs U) (conditional U f i)) ≤
      2*∫ x, g x ∂gibbs U := by
  letI := gibbs_prob u
  have k {v : configuration d N → ℝ} (j : Continuous v) : Integrable v (gibbs U) :=
    j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m : Continuous (xlog ∘ f) := Real.continuous_mul_log.comp p
  have n : Continuous (xlog ∘ conditional U f i) :=
    Real.continuous_mul_log.comp (cond_c u p i)
  have a := k (cond_c u m i)
  have b := k n
  have j := integral_mono ((a.sub b).const_mul (d:ℝ)) ((k (cond_c u q i)).const_mul 2) l
  rw [integral_const_mul,integral_const_mul,cond_int u q] at j
  erw [integral_sub a b,cond_int u m] at j
  unfold prodEnt
  rw [cond_int u p,sub_sub_sub_cancel_right]
  exact j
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

lemma slice_bound (hd : 0 < d) {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    (c : ContDiff ℝ ∞ F) (i : Fin N) (x : configuration d N) :
    (d:ℝ)*(conditional U (xlog ∘ sqX F) i x-xlog (conditional U (sqX F) i x))
      ≤ 2*conditional U (siteEnergy F i) i x := by
  obtain ⟨R,j⟩ := slice_law a i x
  let G := F ∘ update (embedX x) i
  have v := (smooth_weak_gradient d G (c.comp (contDiff_update ∞ _ _))).pull R
  have l := (sharp_log_sobolev hd (norm_nonneg (h i x))).1 _ _ v
  have m (s : unitSphere d) : embedX (update x i s) = update (embedX x) i s.val := by
    funext k
    by_cases height : k = i
    · subst k; simp [embedX]
    simp [embedX,height]
  have n (s : unitSphere d) : update (update (embedX x) i s.val) i = update (embedX x) i :=
    funext fun _ => update_idem _ _ _
  rw [j,j,j]
  simp only [Function.comp_apply,sqX,siteEnergy,m,update_self,n,xlog]
  unfold weakGap entropy at l
  simp only [Function.comp_apply,LinearIsometryEquiv.norm_map,G,restrictToSphere] at l
  exact sub_nonneg.mp l
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma cond_shift (u : Continuous U) (p : Continuous f) (i : Fin N) (t : ℝ) :
    conditional U (fun x => f x+t) i = fun x => conditional U f i x+t := by
  funext x
  have a : good (fun x => Real.exp (U x)) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have c {g : configuration d N → ℝ} (l : Continuous g) :
      Continuous (fun s : unitSphere d => g (update x i s)) :=
    l.comp ((continuous_update (A:=fun _ : Fin N => unitSphere d) i).comp
      ((continuous_const (y:=x)).prodMk continuous_id))
  unfold conditional
  simp_rw [mul_add]
  rw [integral_add (cont_int ((c a.1).mul (c p))) (cont_int ((c a.1).mul continuous_const)),
    integral_mul_const,add_div]
  erw [mul_div_cancel_left₀ _ (fiber_pos a i x).ne']

lemma ent_c [IsFiniteMeasure μ] (p : Continuous f) :
    Continuous (fun t : ℝ => prodEnt μ (fun x => f x+t)) := by
  let F := fun (t : ℝ) (x : configuration d N) => f x+t
  have c : Continuous (uncurry F) := (p.comp continuous_snd).add continuous_fst
  have m := continuous_parametric_integral_of_continuous (μ:=μ) c isCompact_univ
  have j := continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun t x => F t x * Real.log (F t x)) (Real.continuous_mul_log.comp c) isCompact_univ
  simpa [prodEnt,F] using j.sub (Real.continuous_mul_log.comp m)

lemma factor_zero {b : ℝ} (u : Continuous U) (s : factor U b)
    (p : ∀ x, 0 ≤ f x) {L} (l : LipschitzWith L f) :
    (1-b/(d+1))*prodEnt (gibbs U) f ≤
      ∑ i, (prodEnt (gibbs U) f - prodEnt (gibbs U) (conditional U f i)) := by
  letI := gibbs_prob u
  let M := gibbs U
  have c := ent_c (μ:=M) l.continuous
  have j := continuous_finset_sum Finset.univ fun i _ =>
    c.sub (ent_c (μ:=M) (cond_c u l.continuous i))
  have k := (continuous_const (y:=1-b/(d+1))).mul c
  suffices w : (1-b/(d+1))*prodEnt M (fun x => f x+0) ≤
      ∑ i, (prodEnt M (fun x => f x+0) - prodEnt M (fun x => conditional U f i x+0)) by
    simpa [M] using w
  apply le_of_tendsto_of_tendsto (k.continuousWithinAt (s:=Ioi 0) (x:=0))
    (j.continuousWithinAt (s:=Ioi 0) (x:=0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have r : LipschitzWith L (fun x => f x+t) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using l.dist_le_mul x y
  simpa only [cond_shift u l.continuous] using
    s _ (fun x => add_pos_of_nonneg_of_pos (p x) ht) ⟨L,r⟩

theorem spin_of_factor (hd : 0 < d) {b : ℝ}
    {h : Fin N → configuration d N → ambientSpace d} (A : fields U h)
    (fac : factor U b) : spinLSI U (d*(1-b/(d+1))) := by
  intro F c
  have u := field_continuous A
  letI := gibbs_prob u
  change (d*(1-b/(d+1))) * prodEnt (gibbs U) (sqX F) ≤
    2 * ∫ x, ∑ i, siteEnergy F i x ∂gibbs U
  rw [mul_assoc]
  obtain ⟨L,l⟩ := sq_lip c
  have w := factor_zero u fac
    (fun x => sq_nonneg _) l
  apply (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg d)).trans
  rw [integral_finset_sum _ (fun i _ =>
    (energy_c c i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    average_site u l.continuous (energy_c c i) i (slice_bound hd A c i)

theorem spins_lower (hd : 0 < d) (b : ℝ) : allSizes d b (bound d b) := by
  intro N U s F c
  obtain ⟨h,a,e⟩ := s
  have A : fields U h := a
  have u := field_continuous A
  letI := gibbs_prob u
  change bound d b * prodEnt (gibbs U) (sqX F) ≤
    2 * ∫ x, ∑ i, siteEnergy F i x ∂gibbs U
  unfold bound
  rcases le_total (1-b/(d+1)) 0 with j|j
  · rw [max_eq_right j,mul_zero,zero_mul]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [max_eq_left j]
  exact spin_of_factor hd A (factorization hd U (b:=b) ⟨h,a,e⟩) F c
end Spin
end

end TiltedSphere
