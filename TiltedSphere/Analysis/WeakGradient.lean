import TiltedSphere.Analysis.VariationalProblem

/-! Differentiate rotations to prove integration by parts on the sphere. Prove uniqueness, linearity, multiplication and weak closure for the gradient. -/

noncomputable section
namespace TiltedSphere

section
open Set MeasureTheory Filter NormedSpace InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

variable {d : ℕ}

lemma spin_mean (R : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d) (f : ambientSpace d → ℝ) (hf : Continuous f) :
    (∫ x : unitSphere d, f (R x.val) ∂sigma d) = ∫ x : unitSphere d, f x.val ∂sigma d := by
  have h := sigma_invariant R
  have e := integral_map (μ := sigma d) h.measurable.aemeasurable
    (hf.comp (continuous_subtype_val (p := fun x => x ∈ unitSphere d))).aestronglyMeasurable
  rw [h.map_eq] at e
  exact e.symm

def spin (A : ambientSpace d →L[ℝ] ambientSpace d) (h : A ∈ skewAdjoint _) (t : ℝ) : ambientSpace d ≃ₗᵢ[ℝ] ambientSpace d :=
  let +nondep : NormedAlgebra ℚ (ambientSpace d →L[ℝ] ambientSpace d) := .restrictScalars ℚ ℝ _
  Unitary.linearIsometryEquiv ⟨exp (t • A), exp_mem_unitary_of_mem_skewAdjoint
    (by rw [skewAdjoint.mem_iff,star_smul,star_trivial,skewAdjoint.mem_iff.mp h,smul_neg])⟩

lemma has_deriv_at_spin (A : ambientSpace d →L[ℝ] ambientSpace d) (h : A ∈ skewAdjoint _) (t : ℝ) (x : ambientSpace d) :
    HasDerivAt (fun s => spin A h s x) (spin A h t (A x)) t := by
  have e := (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at e
  exact e

lemma spin_zero (A : ambientSpace d →L[ℝ] ambientSpace d) (h : A ∈ skewAdjoint _)
    {f : ambientSpace d → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x : unitSphere d, fderiv ℝ f x.val (A x.val) ∂sigma d) = 0 := by
  let R := spin A h
  let F := fun t (x : unitSphere d) => f (R t x.val)
  let D := fun t (x : unitSphere d) => fderiv ℝ f (R t x.val) (R t (A x.val))
  have cf (t) : Continuous (F t) := hf.continuous.comp ((R t).continuous.comp continuous_subtype_val)
  have c := hf.continuous_fderiv (by simp)
  have cd (t) : Continuous (D t) := (c.comp ((R t).continuous.comp continuous_subtype_val)).clm_apply
    ((R t).continuous.comp (A.continuous.comp continuous_subtype_val))
  obtain ⟨B,b⟩ := (isCompact_univ (X := unitSphere d)).exists_bound_of_continuousOn
    (c.comp continuous_subtype_val).continuousOn
  have bound : ∀ᵐ x ∂sigma d, ∀ t ∈ (univ : Set ℝ), ‖D t x‖ ≤ B * ‖A‖ := by
    filter_upwards with x t _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(R t).norm_map]
    refine mul_le_mul (b (act (R t) x) trivial) ?_ (norm_nonneg _) ((norm_nonneg _).trans
      (b x trivial))
    simpa using A.le_opNorm x.val
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := 0) univ_mem
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cd 0).aestronglyMeasurable bound (integrable_const _)
    (ae_of_all _ fun x t _ => ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (has_deriv_at_spin A h t x.val)))).2
  have eq : (fun t => ∫ x, F t x ∂sigma d) = fun _ : ℝ => ∫ x : unitSphere d, f x.val ∂sigma d :=
    funext fun t => spin_mean (R t) f hf.continuous
  rw [eq] at e
  have r : ∀ y, R 0 y = y := by
    intro y
    change exp ((0 : ℝ) • A) y = y
    have z : (0 : ℝ) • A = (0 : ambientSpace d →L[ℝ] ambientSpace d) := zero_smul ℝ A
    exact congrArg (fun T : ambientSpace d →L[ℝ] ambientSpace d => T y) ((congrArg NormedSpace.exp z).trans NormedSpace.exp_zero)
  simpa only [D,r] using e.unique (hasDerivAt_const _ _)
end

section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}
def wedgeOp (a b : ambientSpace d) := rankOne ℝ a b - rankOne ℝ b a

lemma wedge_skew (a b : ambientSpace d) : wedgeOp a b ∈ skewAdjoint _ := by
  rw [skewAdjoint.mem_iff,ContinuousLinearMap.star_eq_adjoint]
  simp [wedgeOp]

def spinTerm (a b : ambientSpace d) (f : ambientSpace d → ℝ) (x : unitSphere d) :=
  fderiv ℝ (fun y => f y * ⟪b,y⟫) x.val (wedgeOp a b x.val)

lemma spin_formula (a b : ambientSpace d) {f : ambientSpace d → ℝ} (hf : ContDiff ℝ ∞ f) (x : unitSphere d) :
    spinTerm a b f x =
    (⟪b,x.val⟫ * ⟪b,x.val⟫ * ⟪gradient f x.val,a⟫ -
     ⟪b,x.val⟫ * ⟪b,gradient f x.val⟫ * ⟪a,x.val⟫) +
    (⟪b,x.val⟫ * ⟪b,a⟫ - ⟪b,b⟫ * ⟪a,x.val⟫) * f x.val := by
  have p := hf.differentiable (by simp) x.val
  have q := p.hasFDerivAt.mul ((hasFDerivAt_const b x.val).inner ℝ (hasFDerivAt_id x.val))
  simp only [id_eq] at q
  unfold spinTerm
  change fderiv ℝ (f * fun y => ⟪b,y⟫) x.val _ = _
  rw [q.fderiv,real_inner_comm (gradient _ _) b,inner_gradient_left p,inner_gradient_left p]
  simp [wedgeOp,rankOne_apply,fderivInnerCLM_apply,inner_sub_right,real_inner_smul_right]
  ring

lemma coord_pair (u v : ambientSpace d) : ∑ i, u i * v i = ⟪u,v⟫ := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

def axisVec (i : Fin (d+1)) : ambientSpace d := EuclideanSpace.single i 1

lemma spin_sum (a : ambientSpace d) {f : ambientSpace d → ℝ} (hf : ContDiff ℝ ∞ f) (x : unitSphere d) :
    ∑ i, spinTerm a (axisVec i) f x =
    ⟪gradient f x.val,a⟫ - ⟪gradient f x.val,x.val⟫ * ⟪x.val,a⟫ -
      d * f x.val * ⟪x.val,a⟫ := by
  have u (i : Fin (d+1)) : ⟪axisVec i,axisVec i⟫ = 1 := by simp [axisVec]
  simp_rw [spin_formula _ _ hf,u]
  simp only [axisVec,EuclideanSpace.inner_single_left,map_one,one_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,coord_pair,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  rw [real_inner_comm a x.val,real_inner_comm x.val (gradient _ _)]
  simp
  ring
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma continuous_tangent_gradient {f : ambientSpace d → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (tangentGradient f) := by
  have c : Continuous (fun x : unitSphere d => gradient f x.val) :=
    (InnerProductSpace.toDual ℝ (ambientSpace d)).symm.continuous.comp
      ((hf.continuous_fderiv (by simp)).comp continuous_subtype_val)
  exact c.sub ((c.inner continuous_subtype_val).smul continuous_subtype_val)

lemma sphere_ibp (a : ambientSpace d) {f φ : ambientSpace d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ContDiff ℝ ∞ φ) :
    (∫ x, φ x.val * ⟪tangentGradient f x,a⟫ ∂sigma d) =
    ∫ x, f x.val * (d * φ x.val * ⟪x.val,a⟫ - ⟪tangentGradient φ x,a⟫) ∂sigma d := by
  let g := f * φ
  have hg : ContDiff ℝ ∞ g := hf.mul hp
  have hs (b : ambientSpace d) : ContDiff ℝ ∞ (fun y => g y * ⟪b,y⟫) :=
    hg.mul (contDiff_const.inner ℝ contDiff_id)
  have ci (b : ambientSpace d) : Continuous (spinTerm a b g) :=
    (((hs b).continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply
      ((wedgeOp a b).continuous.comp continuous_subtype_val)
  have cf := hf.continuous
  have cp := hp.continuous
  have c := continuous_tangent_gradient hf
  have e := continuous_tangent_gradient hp
  rw [← sub_eq_zero,← integral_sub]
  · calc
      _ = ∫ x, ∑ i, spinTerm a (axisVec i) g x ∂sigma d := by
        apply integral_congr_ae
        filter_upwards with x
        rw [spin_sum a hg]
        have p := hf.differentiable (by simp) x.val
        have q := hp.differentiable (by simp) x.val
        unfold tangentGradient g
        simp only [Pi.mul_apply,inner_sub_left,real_inner_smul_left,inner_gradient_left p,
          inner_gradient_left q,inner_gradient_left (p.mul q),(p.hasFDerivAt.mul q.hasFDerivAt).fderiv,
          ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by
        rw [integral_finset_sum _ (fun i _ => (ci _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        exact Finset.sum_eq_zero fun i _ => spin_zero _ (wedge_skew a (axisVec i)) (hs _)
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

theorem smooth_weak_gradient (d : ℕ) : smoothWeakGradient d := by
  intro f hf
  refine ⟨(hf.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), (continuous_tangent_gradient hf).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_, fun a φ hp => sphere_ibp a hf hp⟩
  filter_upwards with x
  simp [tangentGradient,inner_sub_left,real_inner_smul_left]
end

section
open MeasureTheory
open scoped ContDiff

theorem ae_eq_of_ambient_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : MeasurableSet s) {μ : Measure s} [IsFiniteMeasure μ]
    {f g : s → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (test : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      ∫ x, φ x.val * f x ∂μ = ∫ x, φ x.val * g x ∂μ) : f =ᵐ[μ] g := by
  classical
  let ext (u : s → ℝ) (x : E) := if h : x ∈ s then u ⟨x,h⟩ else 0
  have res (u : s → ℝ) (x : s) : ext u x.val = u x := by simp [ext,x.property]
  have emb := MeasurableEmbedding.subtype_coe hs
  have lift (u : s → ℝ) (hu : Integrable u μ) :
      Integrable (ext u) (μ.map Subtype.val) := by
    rw [emb.integrable_map_iff]
    simpa only [Function.comp_def,res] using hu
  have eq := ae_eq_of_integral_contDiff_smul_eq (lift f hf).locallyIntegrable
    (lift g hg).locallyIntegrable (by
      intro φ h _
      rw [emb.integral_map,emb.integral_map]
      simpa only [res,smul_eq_mul] using test φ h)
  simpa only [res] using emb.ae_map_iff.mp eq
end

section
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {f g : unitSphere d → ℝ} {G F : unitSphere d → ambientSpace d}

theorem isWeakGradient.unique (hf : isWeakGradient f G) (hg : isWeakGradient g F) (e : f =ᵐ[sigma d] g) :
    G =ᵐ[sigma d] F := by
  have coord (i : Fin (d+1)) :
      ∀ᵐ x ∂sigma d, G x i = F x i := by
    let a := EuclideanSpace.single i (1:ℝ)
    have h := ae_eq_of_ambient_tests (Metric.isClosed_sphere.measurableSet)
      ((hf.2.1.integrable (by norm_num)).inner_const a)
      ((hg.2.1.integrable (by norm_num)).inner_const a) (by
        intro φ hφ
        rw [hf.2.2.2 a φ hφ,hg.2.2.2 a φ hφ]
        apply integral_congr_ae
        filter_upwards [e] with x hx
        rw [hx])
    simpa [Filter.EventuallyEq,a,EuclideanSpace.inner_single_right] using h
  filter_upwards [ae_all_iff.mpr coord] with x hx
  ext i
  exact hx i
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f g : unitSphere d → ℝ} {G F : unitSphere d → ambientSpace d}

lemma test_lp {φ : unitSphere d → ℝ} (c : Continuous φ) : MemLp φ 2 (sigma d) :=
  c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 800000 in
lemma isWeakGradient.linear (h : isWeakGradient f G) (l : isWeakGradient g F) (s : ℝ) :
    isWeakGradient (fun x => f x+s*g x) (fun x => G x+s • F x) := by
  refine ⟨h.1.add (l.1.const_mul s),h.2.1.add (l.2.1.const_smul s),?_,?_⟩
  · filter_upwards [h.2.2.1,l.2.2.1] with x a b
    simp [inner_add_left,real_inner_smul_left,a,b]
  intro a φ c
  have cp := c.continuous
  have cg := continuous_tangent_gradient c
  have i (U : unitSphere d → ambientSpace d) (m : MemLp U 2 (sigma d)) :
      Integrable (fun x => φ x.val * ⟪U x,a⟫) (sigma d) :=
    (test_lp (cp.comp continuous_subtype_val)).integrable_mul
      (m.inner_const a)
  have j := test_lp (d:=d)
    (show Continuous (fun x : unitSphere d => d * φ x.val * ⟪x.val,a⟫ - ⟪tangentGradient φ x,a⟫) by fun_prop)
  simp only [inner_add_left,real_inner_smul_left,mul_add,add_mul,mul_left_comm (φ _) s,mul_assoc s]
  erw [integral_add (i _ h.2.1) ((i _ l.2.1).const_mul s),
    integral_add (h.1.integrable_mul j) ((l.1.integrable_mul j).const_mul s),
    integral_const_mul,integral_const_mul,h.2.2.2 a φ c,l.2.2.2 a φ c]
  rfl
end

section
open MeasureTheory
variable {d : ℕ} {f g : unitSphere d → ℝ} {G F : unitSphere d → ambientSpace d}

lemma isWeakGradient.scale (h : isWeakGradient f G) (s : ℝ) : isWeakGradient (fun x => s*f x) (fun x => s • G x) := by
  have z : isWeakGradient (fun _ : unitSphere d => 0) (fun _ => 0) := by
    simpa using h.linear h (-1)
  simpa using z.linear h s

lemma isWeakGradient.congr_ae (h : isWeakGradient f G) (e : f =ᵐ[sigma d] g) : isWeakGradient g G := by
  refine ⟨h.1.ae_eq e,h.2.1,h.2.2.1,?_⟩
  intro a φ c
  rw [h.2.2.2 a φ c]
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx]
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma grad_product {φ ψ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) (q : ContDiff ℝ ∞ ψ)
    (x : unitSphere d) (a : ambientSpace d) :
    ⟪tangentGradient (fun y => φ y*ψ y) x,a⟫ =
      φ x.val*⟪tangentGradient ψ x,a⟫ + ψ x.val*⟪tangentGradient φ x,a⟫ := by
  have u := p.differentiable (by simp) x.val
  have v := q.differentiable (by simp) x.val
  change ⟪tangentGradient (φ * ψ) x,a⟫ = _
  unfold tangentGradient
  simp only [inner_sub_left,real_inner_smul_left,inner_gradient_left
    (u.hasFDerivAt.mul v.hasFDerivAt).differentiableAt,inner_gradient_left u,
    inner_gradient_left v,(u.hasFDerivAt.mul v.hasFDerivAt).fderiv]
  simp
  ring
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

set_option maxHeartbeats 600000 in
lemma isWeakGradient.times (h : isWeakGradient f G) {ψ : ambientSpace d → ℝ} (q : ContDiff ℝ ∞ ψ) :
    isWeakGradient (fun x => f x * ψ x.val) (fun x => ψ x.val • G x + f x • tangentGradient ψ x) := by
  have cq := q.continuous
  have gq := continuous_tangent_gradient q
  have u : MemLp (fun x : unitSphere d => ψ x.val) ⊤ (sigma d) :=
    (cq.comp continuous_subtype_val).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w : MemLp (fun x => f x • tangentGradient ψ x) 2 (sigma d) :=
    (gq.memLp_of_hasCompactSupport (μ:=sigma d) (p:=⊤)
      (HasCompactSupport.of_compactSpace _)).smul h.1
  have v : MemLp (fun x => f x * ψ x.val) 2 (sigma d) := u.mul' h.1
  refine ⟨v,(h.2.1.smul u).add w,?_,?_⟩
  · filter_upwards [h.2.2.1] with x hx
    simp [tangentGradient,inner_add_left,inner_sub_left,real_inner_smul_left,hx]
  intro a φ p
  have cp := p.continuous
  have gp := continuous_tangent_gradient p
  have i : Integrable (fun x : unitSphere d => φ x.val*f x*⟪tangentGradient ψ x,a⟫) (sigma d) :=
    by
      simp_rw [mul_right_comm (φ _) (f _)]
      exact (test_lp (by fun_prop)).integrable_mul h.1
  have j : Integrable (fun x : unitSphere d => (φ x.val*ψ x.val)*⟪G x,a⟫) (sigma d) :=
    (test_lp (by fun_prop)).integrable_mul (h.2.1.inner_const a)
  have t := h.2.2.2 a (fun y => φ y*ψ y) (p.mul q)
  have r : Integrable (fun x : unitSphere d => f x*ψ x.val *
      (d*φ x.val*⟪x.val,a⟫-⟪tangentGradient φ x,a⟫)) (sigma d) :=
    v.integrable_mul (test_lp (by fun_prop))
  simp_rw [grad_product p q] at t
  simp only [inner_add_left,real_inner_smul_left,mul_add,← mul_assoc]
  rw [integral_add j i,t,← eq_sub_iff_add_eq,← integral_sub r i]
  apply integral_congr_ae
  filter_upwards with x
  ring
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

abbrev GradientGraph (d : ℕ) := WithLp 2 (Lp ℝ 2 (sigma d) × Lp (ambientSpace d) 2 (sigma d))
variable {d : ℕ} {f u : unitSphere d → ℝ} {G U : unitSphere d → ambientSpace d}

def isWeakGradient.pack (h : isWeakGradient f G) : GradientGraph d :=
  WithLp.toLp 2 (h.1.toLp f,h.2.1.toLp G)

lemma isWeakGradient.transfer (h : isWeakGradient f G) (a : f =ᵐ[sigma d] u) (b : G =ᵐ[sigma d] U) :
    isWeakGradient u U := by
  have t := h.congr_ae a
  refine ⟨t.1,t.2.1.ae_eq b,?_,?_⟩
  · filter_upwards [t.2.2.1,b] with x hx bx
    rwa [← bx]
  intro y φ c
  rw [← t.2.2.2 y φ c]
  apply integral_congr_ae
  filter_upwards [b] with x bx
  rw [bx]

def isWeakPair (w : GradientGraph d) := isWeakGradient w.fst w.snd
lemma isWeakGradient.packed (h : isWeakGradient f G) : isWeakPair h.pack :=
  h.transfer h.1.coeFn_toLp.symm h.2.1.coeFn_toLp.symm

lemma weak_add {x y : GradientGraph d} (a : isWeakPair x) (b : isWeakPair y) : isWeakPair (x+y) := by
  have h : isWeakGradient (fun z => x.fst z + y.fst z) (fun z => x.snd z + y.snd z) := by
    simpa only [one_mul,one_smul] using isWeakGradient.linear a b 1
  exact h.transfer (Lp.coeFn_add x.fst y.fst).symm (Lp.coeFn_add x.snd y.snd).symm

lemma weak_scale {x : GradientGraph d} (a : isWeakPair x) (s : ℝ) : isWeakPair (s • x) :=
  (isWeakGradient.scale a s).transfer (Lp.coeFn_smul s x.fst).symm (Lp.coeFn_smul s x.snd).symm

def smoothGraph (d : ℕ) : Submodule ℝ (GradientGraph d) where
  carrier := {w | isWeakPair w ∧ ∃ φ : ambientSpace d → ℝ, ContDiff ℝ ∞ φ ∧ w.fst =ᵐ[sigma d] TiltedSphere.restrictToSphere φ}
  zero_mem' := by
    have h := smooth_weak_gradient d (fun _ => 0) contDiff_const
    have l : isWeakGradient (fun _ : unitSphere d => 0) (fun _ => 0) := by simpa using h.linear h (-1)
    exact ⟨l.transfer (Lp.coeFn_zero ℝ 2 (sigma d)).symm (Lp.coeFn_zero (ambientSpace d) 2 (sigma d)).symm,_,contDiff_const (c:=(0:ℝ)),Lp.coeFn_zero ℝ 2 (sigma d)⟩
  add_mem' := by
    rintro x y ⟨hx,φ,c,e⟩ ⟨hy,ψ,p,t⟩
    exact ⟨weak_add hx hy,φ+ψ,c.add p,(Lp.coeFn_add x.fst y.fst).trans (e.add t)⟩
  smul_mem' := by
    rintro s x ⟨hx,φ,c,e⟩
    refine ⟨weak_scale hx s,fun z => s*φ z,contDiff_const.mul c,?_⟩
    exact (Lp.coeFn_smul s x.fst).trans (e.const_smul s)

lemma to_smooth {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) :
    (smooth_weak_gradient d φ p).pack ∈ smoothGraph d :=
  ⟨(smooth_weak_gradient d φ p).packed,φ,p,(smooth_weak_gradient d φ p).1.coeFn_toLp⟩
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma inner_real (v : Lp ℝ 2 (sigma d)) {f : unitSphere d → ℝ} (m : MemLp f 2 (sigma d)) :
    ⟪v,m.toLp f⟫ = ∫ x, v x*f x ∂sigma d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  simp [hx,mul_comm]

lemma inner_field (v : Lp (ambientSpace d) 2 (sigma d)) {G : unitSphere d → ambientSpace d} (m : MemLp G 2 (sigma d)) :
    ⟪v,m.toLp G⟫ = ∫ x, ⟪v x,G x⟫ ∂sigma d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  rw [hx]

lemma weak_limit {w : ℕ → GradientGraph d} {v : GradientGraph d}
    (h : ∀ i, isWeakPair (w i)) (t : Tendsto w atTop (𝓝 v)) : isWeakPair v := by
  have ts : Tendsto (fun i => (w i).snd) atTop (𝓝 v.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto _).comp t
  have tf : Tendsto (fun i => (w i).fst) atTop (𝓝 v.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto _).comp t
  refine ⟨Lp.memLp _,Lp.memLp _,?_,?_⟩
  · obtain ⟨s,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp ts).exists_seq_tendsto_ae
    filter_upwards [l,ae_all_iff.mpr (fun n => (h (s n)).2.2.1)] with x hx e
    exact tendsto_nhds_unique (hx.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun i => (e i).symm)
  intro a φ c
  have cp := c.continuous
  have cg := continuous_tangent_gradient c
  have m := test_lp (show Continuous (fun x : unitSphere d =>
    d*φ x.val*⟪x.val,a⟫-⟪tangentGradient φ x,a⟫) by fun_prop)
  have n : MemLp (fun x : unitSphere d => φ x.val • a) 2 (sigma d) :=
    (show Continuous (fun x : unitSphere d => φ x.val • a) by fun_prop).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have a₁ := ts.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n.toLp _))
  have a₂ := tf.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=m.toLp _))
  simp only [inner_field _ n,inner_real _ m,real_inner_smul_right] at a₁ a₂
  exact tendsto_nhds_unique a₁ (a₂.congr fun i => ((h i).2.2.2 a φ c).symm)
end

end TiltedSphere
