import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Integrate one coordinate of the product Gibbs measure. Establish the conditional expectation and relative entropy identities. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

abbrev siteVector (N : ℕ) := EuclideanSpace ℝ (Fin N)
def good (f : configuration d N → ℝ) := Continuous f ∧ ∀ x, 0 < f x
def coordLip (u : configuration d N → ℝ) (v : siteVector N) :=
  ∀ i x y, |u (update x i y)-u x| ≤ v i*dist y (x i)
def base (d N : ℕ) := Measure.pi (fun _ : Fin N => sigma d)
instance baseProb (d N : ℕ) : IsProbabilityMeasure (base d N) := by unfold base; infer_instance
lemma coord_sum {v : siteVector N} (h : coordLip f v) (x y : configuration d N) :
    |f y-f x| ≤ ∑ i, v i*dist (y i) (x i) := by
  suffices w : ∀ s : Finset (Fin N),
      |f (fun i => if i ∈ s then y i else x i)-f x| ≤ ∑ i ∈ s, v i*dist (y i) (x i) by
    simpa using w Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let height := fun j => if j ∈ s then y j else x j
    have e : (fun j => if j ∈ insert i s then y j else x j) = update height i (y i) := by
      funext j
      by_cases a : j = i
      · subst j; simp
      simp [height,a]
    rw [e,Finset.sum_insert hi]
    have w := h i height (y i)
    rw [show height i = x i by simp [height,hi]] at w
    exact (abs_sub_le _ (f height) _).trans (add_le_add w ih)

def fiber (f : configuration d N → ℝ) (i : Fin N) (x : configuration d N) :=
  ∫ s, f (update x i s) ∂sigma d
lemma fiber_c (c : Continuous f) (i : Fin N) : Continuous (fiber f i) := by
  have t : Continuous (uncurry (fun (x : configuration d N) (s : unitSphere d) => f (update x i s))) :=
    c.comp (continuous_update i)
  simpa [fiber] using continuous_parametric_integral_of_continuous (μ:=sigma d)
    t isCompact_univ

lemma fiber_pos (p : good f) (i : Fin N) (x : configuration d N) : 0 < fiber f i x := by
  have c : Continuous (fun s : unitSphere d => f (update x i s)) :=
    p.1.comp ((continuous_update (A:=fun _ : Fin N => unitSphere d) i).comp ((continuous_const (y:=x)).prodMk continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero c (cont_int c)
    (fun s => (p.2 _).le) (x:=pole d) (p.2 _).ne'

lemma cond_good (u : Continuous U) (p : good f) (i : Fin N) :
    good (conditional U f i) := by
  have a : good (fun x => Real.exp (U x)) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have b : good (fun x => Real.exp (U x)*f x) :=
    ⟨a.1.mul p.1,fun x => mul_pos (a.2 x) (p.2 x)⟩
  exact ⟨(fiber_c b.1 i).div (fiber_c a.1 i) (fun x => (fiber_pos a i x).ne'),
    fun x => div_pos (fiber_pos b i x) (fiber_pos a i x)⟩

lemma fiber_int (c : Continuous f) (i : Fin N) :
    (∫ x, fiber f i x ∂base d N) = ∫ x, f x ∂base d N := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => unitSphere d) i
    have m : MeasurePreserving e (base d (n+1)) ((sigma d).prod (base d n)) :=
      measurePreserving_piFinSuccAbove (fun _ => sigma d) i
    have aux (u : configuration d (n+1) → ℝ) (h : Continuous u) :
        (∫ x, u x ∂base d (n+1)) =
        ∫ y, ∫ s, u (e.symm (s,y)) ∂sigma d ∂base d n := by
      rw [← (m.symm e).integral_comp' u]
      exact integral_prod_symm _ ((m.symm e).integrable_comp_of_integrable
        (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
    rw [aux _ (fiber_c c i),aux _ c]
    apply integral_congr_ae
    filter_upwards with y
    have w (s t : unitSphere d) : update (e.symm (s,y)) i t = e.symm (t,y) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change (update (e.symm (s,y)) i t i,fun j => update (e.symm (s,y)) i t (i.succAbove j)) = _
      ext j
      all_goals simp [e,Fin.succAbove_ne]
    simp only [fiber,w,integral_const,probReal_univ,one_smul]

lemma cond_fix (U f : configuration d N → ℝ) (i : Fin N) (x : configuration d N) (s : unitSphere d) :
    conditional U f i (update x i s) = conditional U f i x := by
  simp only [conditional,update_idem]

def part (U : configuration d N → ℝ) := ∫ x, Real.exp (U x) ∂base d N
lemma part_pos (c : Continuous U) : 0 < part U := by
  letI : Nonempty (configuration d N) := ⟨fun _ => pole d⟩
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=configuration d N)) c.continuousOn
  have i : Integrable (fun x => Real.exp (U x)) (base d N) :=
    c.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w := integral_mono (integrable_const (Real.exp (U x))) i
    (fun y => Real.exp_le_exp.mpr (h (mem_univ y)))
  exact (Real.exp_pos _).trans_le (by simpa [part] using w)

lemma gibbs_int (c : Continuous U) (v : configuration d N → ℝ) :
    (∫ x, v x ∂gibbs U) = (∫ x, Real.exp (U x)*v x ∂base d N)/part U := by
  change (∫ x, v x ∂(base d N).withDensity
    (fun x => ENNReal.ofReal (Real.exp (U x)/part U))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (c.rexp.div_const _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (part_pos c).le),smul_eq_mul]
  ring

lemma tower (u : Continuous U) (p : good f) (i : Fin N) (c : Continuous g)
    (j : ∀ x s, g (update x i s) = g x) :
    (∫ x, conditional U f i x * g x ∂gibbs U) = ∫ x, f x * g x ∂gibbs U := by
  have a : good (fun x => Real.exp (U x)) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have b := cond_good u p i
  rw [gibbs_int u,gibbs_int u,← fiber_int (a.1.mul (b.1.mul c)) i,
    ← fiber_int (a.1.mul (p.1.mul c)) i]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [fiber,j,cond_fix]
  rw [integral_mul_const,← mul_assoc]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  unfold conditional
  erw [mul_div_cancel₀ _ (fiber_pos a i x).ne']

lemma gibbs_prob (u : Continuous U) : IsProbabilityMeasure (gibbs U) := by
  rw [isProbabilityMeasure_iff_real]
  have w := gibbs_int u (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at w
  exact w.trans (div_self (part_pos u).ne')

def raw (μ : Measure (configuration d N)) (f : configuration d N → ℝ) :=
  ∫ x, f x * Real.log (f x) ∂μ
lemma spin_kl [IsFiniteMeasure μ] (p : good f) (q : good g)
    (e : (∫ x, f x ∂μ) = ∫ x, g x ∂μ) :
    (∫ x, f x*Real.log (g x) ∂μ) ≤ raw μ f := by
  have a := p.1.log (fun x => (p.2 x).ne')
  have b := q.1.log (fun x => (q.2 x).ne')
  have i {v : configuration d N → ℝ} (h : Continuous v) : Integrable v μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w := integral_mono (i (p.1.mul b))
    (((i (p.1.mul a)).add (i q.1)).sub (i p.1)) (fun x => by
      have j := Real.log_le_sub_one_of_pos (div_pos (q.2 x) (p.2 x))
      rw [Real.log_div (q.2 x).ne' (p.2 x).ne'] at j
      have l := mul_le_mul_of_nonneg_right j (p.2 x).le
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ (p.2 x).ne'] at l
      simp only [Pi.add_apply,Pi.sub_apply]
      linarith)
  simp only [Pi.add_apply,Pi.sub_apply] at w
  erw [integral_sub ((i (p.1.mul a)).add (i q.1)) (i p.1),
    integral_add (i (p.1.mul a)) (i q.1),e,add_sub_cancel_right] at w
  exact w
end Spin
end

end TiltedSphere
