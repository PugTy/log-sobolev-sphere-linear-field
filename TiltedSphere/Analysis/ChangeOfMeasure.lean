import TiltedSphere.Analysis.ApproximationRate
import TiltedSphere.Analysis.Sharpness

/-! Multiply by the square root of the tilted density and normalize the resulting pair. Combine the energy and entropy identities to recover the original deficit. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma cross_test (h : isWeakGradient f G) {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) :
    (∫ x, φ x.val * (d*height x*f x-⟪G x,(pole d).val⟫) ∂sigma d) =
      ∫ x, ⟪tangentGradient φ x,f x • (pole d).val⟫ ∂sigma d := by
  have i : Integrable (fun x => φ x.val * ⟪G x,(pole d).val⟫) (sigma d) := (test_lp (show Continuous (fun x : unitSphere d => φ x.val) from
    p.continuous.comp continuous_subtype_val)).integrable_mul (h.2.1.inner_const (pole d).val)
  have c := p.continuous
  have g := continuous_tangent_gradient p
  have j : Integrable (fun x => φ x.val * (d*height x*f x)) (sigma d) := by
    simp_rw [← mul_assoc]
    exact (test_lp (by unfold height; fun_prop)).integrable_mul h.1
  have k : Integrable (fun x => f x * (d * φ x.val * ⟪x.val,(pole d).val⟫ -
      ⟪tangentGradient φ x,(pole d).val⟫)) (sigma d) := h.1.integrable_mul (test_lp (by fun_prop))
  simp_rw [mul_sub (φ _)]
  rw [integral_sub j i,h.2.2.2 _ _ p,← integral_sub j k]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right]
  simp [height,pole,EuclideanSpace.inner_single_right]
  ring

lemma HeightField.field_cross_pair (hd : 0 < d) (h : isWeakGradient f G) {u : unitSphere d → ℝ} {U : unitSphere d → ambientSpace d} (l : isWeakGradient u U) :
    (∫ x, u x * (d*height x*f x-⟪G x,(pole d).val⟫) ∂sigma d) =
      ∫ x, ⟪U x,f x • (pole d).val⟫ ∂sigma d := by
  have u : MemLp (fun x : unitSphere d => d*height x) ⊤ (sigma d) :=
    (show Continuous (fun x : unitSphere d => d*height x) by unfold height; fun_prop).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have m : MemLp (fun x => d*height x*f x-⟪G x,(pole d).val⟫) 2 (sigma d) :=
    (h.1.smul u).sub (h.2.1.inner_const _)
  have n : MemLp (fun x => f x • (pole d).val) 2 (sigma d) :=
    (memLp_const (p:=⊤) (μ:=sigma d) (pole d).val).smul h.1
  obtain ⟨w,mw,t⟩ := graph_dense hd l.packed
  have ts : Tendsto (fun i => (w i).snd) atTop (𝓝 l.pack.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto _).comp t
  have tf : Tendsto (fun i => (w i).fst) atTop (𝓝 l.pack.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto _).comp t
  have a := tf.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=m.toLp _))
  have b := ts.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n.toLp _))
  simp only [inner_field _ n,inner_real _ m] at a b
  have e : (∫ x, l.pack.fst x * (d*height x*f x-⟪G x,(pole d).val⟫) ∂sigma d) =
      ∫ x, ⟪l.pack.snd x,f x • (pole d).val⟫ ∂sigma d := by
    refine tendsto_nhds_unique (a.congr ?_) b
    intro i
    obtain ⟨l,φ,c,r⟩ := mw i
    have q := isWeakGradient.unique l (smooth_weak_gradient d φ c) r
    refine Eq.trans ?_ ((cross_test h c).trans ?_)
    · exact integral_congr_ae (r.mul Filter.EventuallyEq.rfl)
    apply integral_congr_ae
    filter_upwards [q] with x hx
    rw [hx]
  refine Eq.trans (integral_congr_ae ?_) (e.trans (integral_congr_ae ?_))
  · exact l.1.coeFn_toLp.symm.mul Filter.EventuallyEq.rfl
  filter_upwards [l.2.1.coeFn_toLp] with x hx
  exact congrArg (fun y => ⟪y,f x • (pole d).val⟫) hx

lemma cross_weak (hd : 0 < d) (h : isWeakGradient f G) :
    (∫ x, f x * (d*height x*f x-⟪G x,(pole d).val⟫) ∂sigma d) =
      ∫ x, ⟪G x,f x • (pole d).val⟫ ∂sigma d :=
  HeightField.field_cross_pair hd h h

lemma balance_weak (hd : 0 < d) (h : isWeakGradient f G) :
    (∫ x, f x*⟪G x,(pole d).val⟫ ∂sigma d) =
      d/2 * ∫ x, height x * f x^2 ∂sigma d := by
  have p := cross_weak hd h
  have i : Integrable (fun x => f x * ⟪G x,(pole d).val⟫) (sigma d) :=
    h.1.integrable_mul (h.2.1.inner_const _)
  have j : Integrable (fun x => height x*f x^2) (sigma d) :=
    h.1.integrable_sq.bdd_mul (show Continuous (height (d:=d)) by unfold height; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using abs_height_le_one x)
  simp_rw [real_inner_smul_right,mul_sub (f _),
    show ∀ x, f x * (d*height x*f x) = d * (height x*f x^2) from fun x => by ring] at p
  rw [integral_sub (j.const_mul _) i,integral_const_mul] at p
  linarith
end

section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

def unwind (k b : ℝ) (v : SobolevPair d) : SobolevPair d :=
  (fun x => v.1 x * exponentialMode b (-k/2) x.val,
   fun x => exponentialMode b (-k/2) x.val • v.2 x + v.1 x • tangentGradient (exponentialMode b (-k/2)) x)

lemma unwind_sq (k b : ℝ) (v : SobolevPair d) (x : unitSphere d) :
    Real.exp (k*height x)/partitionFunction d k * (unwind k b v).1 x ^ 2 = b^2/partitionFunction d k * v.1 x ^ 2 := by
  simp only [unwind,mul_pow,wave_sq]
  rw [neg_mul,Real.exp_neg]
  field_simp

lemma unwind_norm (k b : ℝ) (v : SobolevPair d) (x : unitSphere d) (h : ⟪v.2 x,x.val⟫ = 0) :
    Real.exp (k*height x)/partitionFunction d k * ‖(unwind k b v).2 x‖^2 = b^2/partitionFunction d k *
      (‖v.2 x‖^2 - k*(v.1 x*⟪v.2 x,(pole d).val⟫) +
        k^2/4 * (v.1 x^2-height x^2*v.1 x^2)) := by
  have g : ⟪v.2 x,tangentGradient (exponentialMode b (-k/2)) x⟫ =
      (-k/2 * exponentialMode b (-k/2) x.val)*⟪v.2 x,(pole d).val⟫ := by
    rw [wave_grad,real_inner_smul_right,inner_sub_right,real_inner_smul_right,h]
    ring
  simp only [unwind]
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,g,
    norm_smul,norm_smul,mul_pow,mul_pow ‖v.1 x‖,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,wave_norm]
  have e := wave_sq b (-k) x
  have a : Real.exp (k*height x) * exponentialMode b (-k/2) x.val ^ 2 = b^2 := by
    rw [e,neg_mul,Real.exp_neg]
    field_simp
  linear_combination (‖v.2 x‖^2 - k*(v.1 x*⟪v.2 x,(pole d).val⟫) +
        k^2/4 * (v.1 x^2-height x^2*v.1 x^2)) / partitionFunction d k * a

lemma unwind_log (k b : ℝ) (p : b ≠ 0) (v : SobolevPair d) (x : unitSphere d) :
    Real.exp (k*height x)/partitionFunction d k * ((unwind k b v).1 x ^ 2 * Real.log ((unwind k b v).1 x ^ 2)) =
    b^2/partitionFunction d k * (v.1 x^2*Real.log (v.1 x^2) + Real.log (b^2)*v.1 x^2 - k*(height x*v.1 x^2)) := by
  rw [← mul_assoc,unwind_sq]
  by_cases q : v.1 x = 0
  · simp [q]
  simp only [unwind,mul_pow,wave_sq]
  rw [Real.log_mul (pow_ne_zero _ q) (mul_ne_zero (pow_ne_zero _ p) (Real.exp_pos _).ne'),
    Real.log_mul (pow_ne_zero _ p) (Real.exp_pos _).ne',Real.log_exp]
  ring
end

section
open MeasureTheory

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma log_int (hd : 0 < d) (h : isWeakGradient f G) :
    Integrable (fun x => f x^2 * Real.log (f x^2)) (sigma d) := by
  let q := 2+1/((d:ℝ)+1)
  have p : 2 < q := (subcritical_choice d).1
  have pq : 0 < q := by linarith
  have hq := (moment_of_scalar p (scalar_of_tail p
    (zonal_tail hd q p (subcritical_choice d).2))).1 _ _ h
  have i : Integrable (fun x => |f x| ^ q) (sigma d) := by
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal pq.le] using
      hq.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  exact ((integrable_const (1:ℝ)).add (i.const_mul (2/(q-2)))).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable (h.1.1.pow 2))
    (ae_of_all _ fun x => entropy_growth _ p)

lemma height_integrable (h : isWeakGradient f G) (n : ℕ) :
    Integrable (fun x => height x^n*f x^2) (sigma d) :=
  h.1.integrable_sq.bdd_mul (show Continuous (fun x : unitSphere d => height x^n) by unfold height; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_height_le_one x))
end

section
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {v : SobolevPair d}

lemma unw_energy (hd : 0 < d) (k b : ℝ) (h : v ∈ admissible d) :
    (∫ x, ‖(unwind k b v).2 x‖^2 ∂tiltedLaw d k) =
    b^2/partitionFunction d k * (dirichletEnergy v.2 - k*(d/2 * ∫ x, height x*v.1 x^2 ∂sigma d) +
        k^2/4 * (1-∫ x, height x^2*v.1 x^2 ∂sigma d)) := by
  have i : Integrable (fun x => v.1 x * ⟪v.2 x,(pole d).val⟫) (sigma d) :=
    h.1.1.integrable_mul (h.1.2.1.inner_const _)
  have e := h.1.2.1.norm.integrable_sq
  have s := h.1.1.integrable_sq
  have zc := height_integrable h.1 2
  rw [integral_tilted_law]
  refine Eq.trans (integral_congr_ae (h.1.2.2.1.mono fun x hx => unwind_norm k b v x hx)) ?_
  rw [integral_const_mul,integral_add (by exact e.sub (i.const_mul k))
    (by exact ((show Integrable (fun x => v.1 x^2-height x^2*v.1 x^2) (sigma d) from s.sub zc).const_mul _)),
    integral_sub e (i.const_mul k),integral_const_mul,integral_const_mul,
    integral_sub s zc,h.2,balance_weak hd h.1]
  rfl

lemma unw_ent (hd : 0 < d) (k b : ℝ) (p : b ≠ 0) (h : v ∈ admissible d) :
    entropy (tiltedLaw d k) (fun x => (unwind k b v).1 x ^ 2) =
    b^2/partitionFunction d k * ((∫ x, v.1 x^2 * Real.log (v.1 x^2) ∂sigma d) -
      k*(∫ x, height x*v.1 x^2 ∂sigma d)+Real.log (partitionFunction d k)) := by
  have i := log_int hd h.1
  have j := h.1.1.integrable_sq.const_mul (Real.log (b^2))
  have a := height_integrable h.1 1
  simp only [pow_one] at a
  unfold entropy
  rw [integral_tilted_law,integral_tilted_law]
  simp_rw [unwind_log k b p,unwind_sq]
  rw [integral_const_mul,integral_const_mul,integral_sub (by exact i.add j) (a.const_mul k),
    integral_add i j,integral_const_mul,integral_const_mul,h.2,mul_one,mul_one,
    Real.log_div (pow_ne_zero _ p) (partition_function_pos _ _).ne']
  ring

lemma unw_gap (hd : 0 < d) (k b : ℝ) (p : b ≠ 0) (h : v ∈ admissible d) :
    weakGap k d (unwind k b v).1 (unwind k b v).2 =
    2*(b^2/partitionFunction d k)*(functional k v-minimumValue d k) := by
  unfold weakGap
  rw [unw_energy hd k b h,unw_ent hd k b p h]
  unfold functional perturbation minimumValue
  ring
end

section
open MeasureTheory

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

def rescale (s : ℝ) (u : SobolevPair d) : SobolevPair d :=
  (fun x => s*u.1 x, fun x => s • u.2 x)
def mass (f : unitSphere d → ℝ) := ∫ x, f x^2 ∂sigma d

lemma unit_mass (h : isWeakGradient f G) {b : ℝ} (p : b ≠ 0) (m : mass f = b^2) :
    rescale b⁻¹ (f,G) ∈ admissible d := by
  refine ⟨h.scale _,?_⟩
  simp only [rescale,mul_pow,integral_const_mul]
  unfold mass at m
  rw [m,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ p)]

lemma gap_congr (k : ℝ) {v : SobolevPair d} (h : isWeakGradient f G) (l : isWeakGradient v.1 v.2)
    (a : f =ᵐ[sigma d] v.1) : weakGap k d f G = weakGap k d v.1 v.2 := by
  have g := isWeakGradient.unique h l a
  unfold weakGap entropy
  simp only [integral_tilted_law]
  have e : (∫ x, Real.exp (k*height x)/partitionFunction d k * f x^2 ∂sigma d) =
      ∫ x, Real.exp (k*height x)/partitionFunction d k * v.1 x^2 ∂sigma d :=
    integral_congr_ae (by filter_upwards [a] with x hx; rw [hx])
  rw [e]
  congr 2
  · apply integral_congr_ae
    filter_upwards [g] with x hx
    rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [a] with x hx
  rw [hx]

theorem change_of_measure (hd : 0 < d) (k : ℝ) : changeOfMeasure d k := by
  intro f G h
  let u := fun x => f x * exponentialMode 1 (k/2) x.val
  let V := fun x => exponentialMode 1 (k/2) x.val • G x + f x • tangentGradient (exponentialMode 1 (k/2)) x
  have l : isWeakGradient u V := h.times (cont_diff_wave 1 (k/2))
  have n : 0 ≤ mass u := integral_nonneg fun x => sq_nonneg _
  rcases n.eq_or_lt with q|q
  · have z0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      l.1.integrable_sq).mp q.symm
    have e : isExtremal k f := by
      refine ⟨0,Or.inl ?_⟩
      filter_upwards [z0] with x hx
      simpa [u,exponentialMode,Real.exp_ne_zero] using hx
    exact Or.inl ⟨e,evaluate_extremals d k f G h e⟩
  let b := Real.sqrt (mass u)
  have p : 0 < b := Real.sqrt_pos.mpr q
  let v := rescale b⁻¹ (u,V)
  have m : v ∈ admissible d := unit_mass l p.ne' (Real.sq_sqrt n).symm
  have e : f =ᵐ[sigma d] (unwind k b v).1 := by
    filter_upwards with x
    simp only [unwind,v,rescale,u,exponentialMode,neg_div,neg_mul,Real.exp_neg]
    field_simp
  have j : changeOfVariables k v f := by
    refine ⟨b,?_⟩
    filter_upwards [e] with x hx
    rw [hx]
    simp only [unwind,exponentialMode,height]
    ring_nf
  refine Or.inr ⟨v,m,j,2*(b^2/partitionFunction d k),mul_pos (by norm_num)
    (div_pos (sq_pos_of_pos p) (partition_function_pos _ _)),?_⟩
  exact (gap_congr k (v:=unwind k b v) h (m.1.times (cont_diff_wave b (-k/2))) e).trans
    (unw_gap hd k b p.ne' m)
end

end TiltedSphere
