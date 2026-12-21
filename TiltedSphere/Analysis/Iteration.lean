import TiltedSphere.Analysis.Conditional
import TiltedSphere.Main.TheoremOne

/-! Normalize the exponential update of a positive density. Control its entropy through iteration. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma cond_mass (u : Continuous U) (p : good f) (i : Fin N) :
    (∫ x, conditional U f i x ∂gibbs U) = ∫ x, f x ∂gibbs U := by
  simpa using tower u p i (continuous_const (y:=(1:ℝ))) (fun _ _ => rfl)

lemma spin_mass_pos [IsProbabilityMeasure μ] (p : good f) : 0 < ∫ x, f x ∂μ := by
  letI : Nonempty (configuration d N) := ⟨fun _ => pole d⟩
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=configuration d N)) p.1.continuousOn
  have i : Integrable f μ :=
    p.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w := integral_mono (integrable_const (f x)) i (fun y => h (mem_univ y))
  exact (p.2 x).trans_le (by simpa using w)

lemma entropy_nn [IsProbabilityMeasure μ] (p : good f) : 0 ≤ prodEnt μ f := by
  let m := ∫ x, f x ∂μ
  have c : good (fun _ : configuration d N => m) := ⟨continuous_const,fun _ => spin_mass_pos p⟩
  have j := spin_kl (μ:=μ) p c (by simp [m])
  rw [integral_mul_const] at j
  exact sub_nonneg.mpr j

lemma cond_drop (u : Continuous U) (p : good f) (i : Fin N) :
    prodEnt (gibbs U) (conditional U f i) ≤ prodEnt (gibbs U) f := by
  letI := gibbs_prob u
  have q := cond_good u p i
  have m := cond_mass u p i
  have j := tower u p i (q.1.log fun x => (q.2 x).ne')
    (fun x s => congrArg Real.log (cond_fix U f i x s))
  unfold prodEnt
  rw [m,j]
  exact sub_le_sub (spin_kl p q m.symm) le_rfl

lemma ent_upper [IsProbabilityMeasure μ] (p : good f) {v : siteVector N}
    (h : coordLip (Real.log ∘ f) v) :
    prodEnt μ f ≤ (∫ x, f x ∂μ)*(N*(‖v‖*2)) := by
  letI : Nonempty (configuration d N) := ⟨fun _ => pole d⟩
  obtain ⟨x,_,m⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=configuration d N)) p.1.continuousOn
  have i : Integrable f μ :=
    p.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w : f x ≤ ∫ y, f y ∂μ := by
    simpa using integral_mono (integrable_const (f x)) i (fun y => m (mem_univ y))
  have b (y : configuration d N) : Real.log (f y) ≤ Real.log (∫ height, f height ∂μ)+N*(‖v‖*2) := by
    have j := (le_abs_self _).trans (coord_sum h x y)
    have l := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      mul_le_mul ((le_abs_self (v k)).trans (by simpa using PiLp.norm_apply_le v k))
        (show dist (y k) (x k) ≤ (2:ℝ) by
          rw [Subtype.dist_eq,dist_eq_norm]
          simpa [norm_val_eq_one] using (norm_sub_le (y k).val (x k).val).trans
            (by rw [norm_val_eq_one,norm_val_eq_one]; norm_num : _ ≤ (2:ℝ)))
        dist_nonneg (norm_nonneg v)
    simp only [comp_apply] at j
    simp at l
    linarith [Real.log_le_log (p.2 x) w]
  have height := integral_mono
    ((p.1.mul (p.1.log fun y => (p.2 y).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (i.mul_const _) (fun y => mul_le_mul_of_nonneg_left (b y) (p.2 y).le)
  simp only [integral_mul_const] at height
  unfold prodEnt
  linarith

def score (U f : configuration d N → ℝ) (x : configuration d N) :=
  ∑ i, Real.log (conditional U f i x)
def step (U : configuration d N → ℝ) (α : ℝ) (f g : configuration d N → ℝ) :=
  good g ∧ (∫ x, g x ∂gibbs U) = (∫ x, f x ∂gibbs U) ∧
  ∃ C : ℝ, ∀ x, score U f x = α*Real.log (g x)+C
lemma step_exists (u : Continuous U) (p : good f) {α : ℝ} (a : 0 < α) :
    ∃ g, step U α f g := by
  letI := gibbs_prob u
  let v := fun x => Real.exp (score U f x/α)
  have c : Continuous (score U f) := continuous_finset_sum _ fun i _ =>
    (cond_good u p i).1.log fun x => ((cond_good u p i).2 x).ne'
  have j : good v := ⟨(c.div_const _).rexp,fun _ => Real.exp_pos _⟩
  let partitionFunction := (∫ x, f x ∂gibbs U)/(∫ x, v x ∂gibbs U)
  have height : 0 < partitionFunction := div_pos (spin_mass_pos p) (spin_mass_pos j)
  refine ⟨fun x => partitionFunction*v x,⟨continuous_const.mul j.1,fun x => mul_pos height (j.2 x)⟩,
    ?_,-α*Real.log partitionFunction,?_⟩
  · rw [integral_const_mul]
    exact div_mul_cancel₀ _ (spin_mass_pos j).ne'
  intro x
  rw [Real.log_mul height.ne' (j.2 x).ne']
  unfold v
  rw [Real.log_exp,mul_add,mul_div_cancel₀ _ a.ne']
  ring

lemma step_pair (u : Continuous U) {α C : ℝ} (q : good g)
    (w : ∀ x, score U f x = α*Real.log (g x)+C)
    {v : configuration d N → ℝ} (h : good v) :
    (∫ x, v x * score U f x ∂gibbs U) =
      α*(∫ x, v x * Real.log (g x) ∂gibbs U)+C*(∫ x, v x ∂gibbs U) := by
  letI := gibbs_prob u
  have i : Integrable v (gibbs U) := h.1.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun x => v x * Real.log (g x)) (gibbs U) :=
    (h.1.mul (q.1.log (fun x => (q.2 x).ne'))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [show ∀ x, v x * score U f x = α*(v x*Real.log (g x))+C*v x from
    fun x => by rw [w]; ring]
  rw [integral_add (j.const_mul _) (i.const_mul _),integral_const_mul,integral_const_mul]

lemma score_int (u : Continuous U) (p : good f) (q : good g) :
    (∫ x, g x * score U f x ∂gibbs U) =
      ∑ i, ∫ x, conditional U g i x * Real.log (conditional U f i x) ∂gibbs U := by
  letI := gibbs_prob u
  have c (i) := (cond_good u p i).1.log fun x => ((cond_good u p i).2 x).ne'
  simp only [score,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ =>
    (q.1.mul (c i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_congr rfl fun i _ => (tower u q i (c i)
    (fun x s => congrArg Real.log (cond_fix U f i x s))).symm

def phi (U : configuration d N → ℝ) (α : ℝ) (f : configuration d N → ℝ) :=
  (∑ i, prodEnt (gibbs U) (conditional U f i)) - α*prodEnt (gibbs U) f
lemma step_mono (u : Continuous U) (p : good f) {α : ℝ} (a : 0 < α) (s : step U α f g) :
    phi U α f ≤ phi U α g := by
  letI := gibbs_prob u
  obtain ⟨q,m,C,w⟩ := s
  have j := step_pair u q w p
  have k := step_pair u q w q
  rw [score_int u p p] at j
  rw [score_int u p q,m] at k
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    spin_kl (μ:=gibbs U) (cond_good u q i) (cond_good u p i)
      (by rw [cond_mass u q,cond_mass u p,m]))
  have height := mul_le_mul_of_nonneg_left (spin_kl p q m.symm) a.le
  unfold raw at height l
  simp only [phi,prodEnt,cond_mass u p,cond_mass u q,m,Finset.sum_sub_distrib]
  linarith only [j,k,l,height]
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
def contracts (U : configuration d N → ℝ) (α r : ℝ) :=
  ∀ {f g : configuration d N → ℝ} {v : siteVector N}, good f → step U α f g →
    (∀ i, 0 ≤ v i) → coordLip (Real.log ∘ f) v →
      ∃ w : siteVector N, (∀ i, 0 ≤ w i) ∧ coordLip (Real.log ∘ g) w ∧ ‖w‖ ≤ r*‖v‖
lemma iterate_phi (u : Continuous U) {α r : ℝ} (a : 0 < α) (height : 0 ≤ r) (l : r < 1)
    (c : contracts U α r) (p : good f) {v : siteVector N} (t : ∀ i, 0 ≤ v i)
    (h : coordLip (Real.log ∘ f) v) : phi U α f ≤ 0 := by
  letI := gibbs_prob u
  have j (k : ℕ) : phi U α f ≤ N*((∫ x, f x ∂gibbs U)*(N*((r^k*‖v‖)*2))) := by
    induction k generalizing f v with
    | zero =>
      rw [pow_zero,one_mul]
      apply (sub_le_self _ (mul_nonneg a.le (entropy_nn p))).trans
      simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        (cond_drop u p i).trans (ent_upper p h)
    | succ k ih =>
      obtain ⟨g,s⟩ := step_exists u p a
      obtain ⟨w,b,e,m⟩ := c p s t h
      refine (step_mono u p a s).trans ((ih s.1 b e).trans ?_)
      rw [s.2.1,pow_succ,mul_assoc (r^k) r]
      have := spin_mass_pos (μ:=gibbs U) p
      gcongr
  have y := (((tendsto_pow_atTop_nhds_zero_of_lt_one height l).mul_const ‖v‖).mul_const
    (2:ℝ)).const_mul (N:ℝ)
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
    ((y.const_mul (∫ x, f x ∂gibbs U)).const_mul (N:ℝ)) (Eventually.of_forall j)
end Spin
end

end TiltedSphere
