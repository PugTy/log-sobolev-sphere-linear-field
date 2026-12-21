import TiltedSphere.Analysis.Averages

/-! Approximate weak gradient pairs by smooth pairs in the graph norm. Pass the chain rule to the limit and show that taking absolute values preserves energy. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

theorem weak_pair_zero_of_orthogonal (hd : 0 < d) (h : isWeakGradient f G)
    (o : ∀ φ : ambientSpace d → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, f x*φ x.val ∂sigma d) + (∫ x, ⟪G x,tangentGradient φ x⟫ ∂sigma d) = 0) :
    f =ᵐ[sigma d] 0 ∧ G =ᵐ[sigma d] 0 := by
  have i := h.1.integrable (by norm_num)
  have w : weakPoisson f G f := ⟨h,i,fun φ c => by linarith [o φ c]⟩
  have m : (∫ x, f x ∂sigma d) = 0 := by
    simpa [tangentGradient,gradient] using o (fun _ => 1) contDiff_const
  have e (n : ℕ) (a : unitSphere d) : moment a f n = 0 := by
    induction n with
    | zero => simp [moment,m]
    | succ n ih =>
      have j := poisson_moment a w n
      rw [ih] at j
      apply mul_left_cancel₀ (show (1+((n:ℝ)+1)*(n+d)) ≠ 0 by positivity)
      linarith
  have z : f =ᵐ[sigma d] (fun _ => 0) := by
    apply avg_identify hd i continuous_const
    have q : capAverage f = fun _ _ => 0 := by funext n a; simp [capAverage,e]
    rw [q]
    exact Metric.tendstoUniformly_iff.mpr fun ε p => Eventually.of_forall fun x y => by simpa
  have hz : isWeakGradient (fun _ : unitSphere d => 0) (fun _ => 0) := by
    simpa using h.linear h (-1)
  exact ⟨z,h.unique hz z⟩
end

section
open MeasureTheory Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

lemma weak_orth (hd : 0 < d) {x : GradientGraph d} (h : isWeakPair x)
    (o : x ∈ (smoothGraph d)ᗮ) : x = 0 := by
  have t (φ : ambientSpace d → ℝ) (c : ContDiff ℝ ∞ φ) :
      (∫ y, x.fst y*φ y.val ∂sigma d) + (∫ y, ⟪x.snd y,tangentGradient φ y⟫ ∂sigma d) = 0 := by
    have e := (Submodule.mem_orthogonal _ _).mp o _ (to_smooth c)
    rw [real_inner_comm,WithLp.prod_inner_apply] at e
    exact (congrArg₂ (· + ·) (inner_real x.fst (smooth_weak_gradient d φ c).1)
      (inner_field x.snd (smooth_weak_gradient d φ c).2.1)).symm.trans e
  obtain ⟨f,g⟩ := weak_pair_zero_of_orthogonal hd h t
  have u : x.fst = 0 := Lp.ext (f.trans (Lp.coeFn_zero _ _ _).symm)
  have v : x.snd = 0 := Lp.ext (g.trans (Lp.coeFn_zero _ _ _).symm)
  apply (WithLp.equiv 2 _).injective; exact Prod.ext u v

theorem graph_dense (hd : 0 < d) {x : GradientGraph d} (h : isWeakPair x) :
    ∃ w : ℕ → GradientGraph d, (∀ i, w i ∈ smoothGraph d) ∧ Tendsto w atTop (𝓝 x) := by
  let K := (smoothGraph d).topologicalClosure
  haveI : CompleteSpace K := (smoothGraph d).isClosed_topologicalClosure.completeSpace_coe
  let y := K.starProjection x
  have hy : y ∈ K := K.orthogonalProjection x |>.property
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show y ∈ closure (smoothGraph d : Set (GradientGraph d)) from hy)
  have a : isWeakPair y := weak_limit (fun i => (m i).1) t
  have b : isWeakPair (x-y) := by
    simpa [sub_eq_add_neg] using weak_add h (weak_scale a (-1))
  have o : x-y ∈ Kᗮ := sub_starProjection_mem_orthogonal x
  have z := weak_orth hd b (Submodule.orthogonal_le (smoothGraph d).le_topologicalClosure o)
  exact ⟨w,m,by rw [sub_eq_zero.mp z]; exact t⟩
end

section
open MeasureTheory Filter Topology

variable {d : ℕ}
lemma graph_subseq {w : ℕ → GradientGraph d} {v : GradientGraph d}
    (t : Tendsto w atTop (𝓝 v)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂sigma d,
      Tendsto (fun i => (w (s i)).fst x) atTop (𝓝 (v.fst x)) ∧
      Tendsto (fun i => (w (s i)).snd x) atTop (𝓝 (v.snd x)) := by
  have a : Tendsto (fun i => (w i).fst) atTop (𝓝 v.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto _).comp t
  obtain ⟨s,m,b⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  have c : Tendsto (fun i => (w (s i)).snd) atTop (𝓝 v.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto _).comp (t.comp m.tendsto_atTop)
  obtain ⟨r,l,e⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  refine ⟨s ∘ r,m.comp l,?_⟩
  filter_upwards [b,e] with x bx ex
  exact ⟨bx.comp l.tendsto_atTop,ex⟩
end

section
open MeasureTheory Filter Topology Set
variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup V]

theorem dominated_lp {u v : ℕ → Lp V 2 μ} {a b : Lp V 2 μ}
    (t : Tendsto u atTop (𝓝 a))
    (l : ∀ i, ∀ᵐ x ∂μ, ‖v i x‖ ≤ ‖u i x‖)
    (e : ∀ᵐ x ∂μ, Tendsto (fun i => v i x) atTop (𝓝 (b x))) :
    Tendsto v atTop (𝓝 b) := by
  have h := unifIntegrable_of_tendsto_Lp (by norm_num : (1:ENNReal) ≤ 2)
    (by norm_num) (fun n => Lp.memLp (u n)) (Lp.memLp a)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp t)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_Lp_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (Lp.memLp (v n)).1) (Lp.memLp b) ?_ ?_ e
  · intro ε p
    obtain ⟨δ,q,m⟩ := h p
    refine ⟨δ,q,fun i s hs b => le_trans (eLpNorm_mono_ae ?_) (m i s hs b)⟩
    filter_upwards [l i] with x hx
    by_cases y : x ∈ s <;> simp [y,hx]
  · intro ε _
    exact ⟨univ,measure_ne_top _ _,fun _ => by simp⟩
end

section
open MeasureTheory Filter Topology

variable {d : ℕ}

lemma chain_limit {w : ℕ → GradientGraph d} {v : GradientGraph d}
    {f : ℕ → unitSphere d → ℝ} {G : ℕ → unitSphere d → ambientSpace d} {u : unitSphere d → ℝ} {V : unitSphere d → ambientSpace d}
    (t : Tendsto w atTop (𝓝 v)) (h : ∀ i, isWeakGradient (f i) (G i))
    (l : ∀ i x, ‖f i x‖ ≤ ‖(w i).fst x‖)
    (r : ∀ i x, ‖G i x‖ ≤ ‖(w i).snd x‖)
    (m : MemLp u 2 (sigma d)) (n : MemLp V 2 (sigma d))
    (e : ∀ᵐ x ∂sigma d, Tendsto (fun i => f i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => G i x) atTop (𝓝 (V x))) : isWeakGradient u V := by
  let A := fun i => (h i).pack
  let B : GradientGraph d := WithLp.toLp 2 (m.toLp u,n.toLp V)
  have f₁ (i) : (A i).fst =ᵐ[sigma d] f i := (h i).1.coeFn_toLp
  have f₂ (i) : (A i).snd =ᵐ[sigma d] G i := (h i).2.1.coeFn_toLp
  have a : Tendsto (fun i => (A i).fst) atTop (𝓝 B.fst) := by
    refine dominated_lp (u:=fun i => (w i).fst)
      (((WithLp.continuous_fst 2 _ _).tendsto v).comp t) ?_ ?_
    · intro i
      filter_upwards [f₁ i] with x hx
      rw [hx]; exact l i x
    filter_upwards [ae_all_iff.mpr f₁,m.coeFn_toLp,e] with x hx j p
    change Tendsto _ _ (𝓝 (m.toLp u x))
    rw [j]
    exact p.1.congr (fun i => (hx i).symm)
  have b : Tendsto (fun i => (A i).snd) atTop (𝓝 B.snd) := by
    refine dominated_lp (u:=fun i => (w i).snd)
      (((WithLp.continuous_snd 2 _ _).tendsto v).comp t) ?_ ?_
    · intro i
      filter_upwards [f₂ i] with x hx
      rw [hx]; exact r i x
    filter_upwards [ae_all_iff.mpr f₂,n.coeFn_toLp,e] with x hx j p
    change Tendsto _ _ (𝓝 (n.toLp V x))
    rw [j]
    exact p.2.congr (fun i => (hx i).symm)
  have z : Tendsto A atTop (𝓝 B) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (a.prodMk_nhds b)
  exact isWeakGradient.transfer (weak_limit (fun i => (h i).packed) z) m.coeFn_toLp n.coeFn_toLp
end

section
open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {F D : ℝ → ℝ} {f : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma grad_chain (df : ∀ t, HasDerivAt F (D t) t)
    {φ : ambientSpace d → ℝ} (p : ContDiff ℝ ∞ φ) (x : unitSphere d) :
    tangentGradient (F ∘ φ) x = D (φ x.val) • tangentGradient φ x := by
  have v := p.differentiable (by simp) x.val
  have h := (df (φ x.val)).hasFDerivAt.comp x.val v.hasFDerivAt
  apply ext_inner_right ℝ
  intro a
  unfold tangentGradient
  simp only [inner_sub_left,real_inner_smul_left,inner_gradient_left h.differentiableAt,
    inner_gradient_left v,h.fderiv]
  simp
  ring

lemma smooth_chain (c : ContDiff ℝ ∞ F) (df : ∀ t, HasDerivAt F (D t) t)
    {v : GradientGraph d} (h : v ∈ smoothGraph d) :
    isWeakGradient (fun x => F (v.fst x)) (fun x => D (v.fst x) • v.snd x) := by
  obtain ⟨a,φ,p,e⟩ := h
  have j := isWeakGradient.unique a (smooth_weak_gradient d φ p) e
  apply (smooth_weak_gradient d (F ∘ φ) (c.comp p)).transfer
  · filter_upwards [e] with x hx
    rw [hx]; rfl
  filter_upwards [e,j] with x hx jx
  rw [grad_chain df p,hx,jx]
  rfl

lemma smul_bound (l : ∀ t, |D t| ≤ 1) (t : ℝ) (u : ambientSpace d) :
    ‖D t • u‖ ≤ ‖u‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (l t)

theorem isWeakGradient.chain (hd : 0 < d) (h : isWeakGradient f G)
    (c : ContDiff ℝ ∞ F) (df : ∀ t, HasDerivAt F (D t) t)
    (cd : Continuous D) (l : ∀ t, ‖F t‖ ≤ ‖t‖) (r : ∀ t, |D t| ≤ 1) :
    isWeakGradient (fun x => F (f x)) (fun x => D (f x) • G x) := by
  obtain ⟨w,m,t⟩ := graph_dense hd h.packed
  obtain ⟨s,a,b⟩ := graph_subseq t
  refine chain_limit (t.comp a.tendsto_atTop) (fun i => smooth_chain c df (m (s i)))
    (fun i x => l _) (fun i x => smul_bound r _ _) ?_ ?_ ?_
  · exact h.1.mono (c.continuous.comp_aestronglyMeasurable h.1.1) (ae_of_all _ fun x => l _)
  · exact h.2.1.mono ((cd.comp_aestronglyMeasurable h.1.1).smul h.2.1.1)
      (ae_of_all _ fun x => smul_bound r _ _)
  filter_upwards [b,h.1.coeFn_toLp,h.2.1.coeFn_toLp] with x hx fx gx
  rw [← fx,← gx]
  exact ⟨(c.continuous.tendsto _).comp hx.1,((cd.tendsto _).comp hx.1).smul hx.2⟩
end

section
open MeasureTheory

variable {d : ℕ} {f g : unitSphere d → ℝ} {G F : unitSphere d → ambientSpace d}

def polarity (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

def modulusRule (d : ℕ) :=
  ∀ (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d), isWeakGradient f G →
    isWeakGradient (fun x => |f x|) (fun x => polarity (f x) • G x)

lemma isWeakGradient.half (h : isWeakGradient f G) (l : isWeakGradient g F) (s : ℝ) :
    isWeakGradient (fun x => (1/2:ℝ)*(f x+s*g x))
      (fun x => (1/2:ℝ) • (G x+s • F x)) :=
  (h.linear l s).scale (1/2)

lemma gate_value {u t : ℝ} (p : |u| < |t| ∨ u = 0 ∧ t = 0) :
    (1/2:ℝ)*(|u+1*t|+ -1*|u+ -1*t|) = polarity t*u ∧
    polarity (u+1*t) = polarity t ∧ polarity (u+ -1*t) = -polarity t := by
  rcases p with h|⟨rfl,rfl⟩
  · rcases le_or_gt 0 t with r|r
    · rw [abs_of_nonneg r,abs_lt] at h
      have j : 0 < t := by linarith
      simp only [polarity,abs_of_pos (show 0 < u+1*t by linarith),
        abs_of_neg (show u+ -1*t < 0 by linarith)]
      split_ifs <;> first | linarith | constructor <;> first | linarith | norm_num
    · rw [abs_of_neg r,abs_lt] at h
      simp only [polarity,abs_of_neg (show u+1*t < 0 by linarith),
        abs_of_pos (show 0 < u+ -1*t by linarith)]
      split_ifs <;> first | linarith | constructor <;> first | linarith | norm_num
  · norm_num [polarity]

lemma isWeakGradient.gate (rule : modulusRule d) (h : isWeakGradient f G) (l : isWeakGradient g F)
    (b : ∀ x, |f x| < |g x| ∨ f x = 0 ∧ g x = 0) :
    isWeakGradient (fun x => polarity (g x)*f x) (fun x => polarity (g x) • G x) := by
  have a := (rule _ _ (h.linear l 1)).half (rule _ _ (h.linear l (-1))) (-1)
  convert a using 1
  · exact funext fun x => (gate_value (b x)).1.symm
  · funext x
    rw [(gate_value (b x)).2.1,(gate_value (b x)).2.2]
    module
end

section
open Filter Topology
open scoped ContDiff

def smoothModulus (δ t : ℝ) := Real.sqrt (t^2+δ^2)-δ
def smoothModulusSlope (δ t : ℝ) := t/Real.sqrt (t^2+δ^2)

lemma soft_facts {δ : ℝ} (p : 0 < δ) :
    ContDiff ℝ ∞ (smoothModulus δ) ∧ (∀ t, HasDerivAt (smoothModulus δ) (smoothModulusSlope δ t) t) ∧
    Continuous (smoothModulusSlope δ) ∧ (∀ t, ‖smoothModulus δ t‖ ≤ ‖t‖) ∧ ∀ t, |smoothModulusSlope δ t| ≤ 1 := by
  have n (t : ℝ) : 0 < t^2+δ^2 := by positivity
  have l (t : ℝ) : |t| ≤ Real.sqrt (t^2+δ^2) := by
    rw [Real.le_sqrt (abs_nonneg _) (n t).le,sq_abs]
    simp [sq_nonneg]
  refine ⟨((contDiff_id.pow 2 |>.add contDiff_const).sqrt
    (fun t => (n t).ne')).sub contDiff_const,?_,?_,?_,?_⟩
  · intro t
    have e := ((((hasDerivAt_id' t).pow 2).add_const (δ^2)).sqrt (n t).ne').sub_const δ
    apply e.congr_deriv
    unfold smoothModulusSlope
    simp only [Pi.pow_apply]
    field_simp
    ring
  · exact continuous_id.div (by fun_prop) (fun t => (Real.sqrt_pos.mpr (n t)).ne')
  · intro t
    rw [Real.norm_eq_abs,Real.norm_eq_abs,smoothModulus,abs_le]
    have h := Real.sq_sqrt (n t).le
    have j := Real.sqrt_nonneg (t^2+δ^2)
    constructor <;> nlinarith [abs_nonneg t,sq_abs t,mul_nonneg (abs_nonneg t) p.le]
  intro t
  rw [smoothModulusSlope,abs_div,abs_of_pos (Real.sqrt_pos.mpr (n t)),div_le_iff₀ (Real.sqrt_pos.mpr (n t)),one_mul]
  exact l t

lemma soft_limit {δ : ℕ → ℝ} (t : Tendsto δ atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => smoothModulus (δ n) x) atTop (𝓝 |x|) ∧
    Tendsto (fun n => smoothModulusSlope (δ n) x) atTop (𝓝 (polarity x)) := by
  have l : Tendsto (fun n => Real.sqrt (x^2+δ n^2)) atTop (𝓝 |x|) := by
    rw [← Real.sqrt_sq_eq_abs]; simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using ((t.pow 2).const_add (x^2)).sqrt
  refine ⟨by simpa [smoothModulus] using l.sub t,?_⟩
  by_cases e : x = 0
  · simp [e,smoothModulusSlope,polarity]
  have h : x/|x| = polarity x := by
    rcases lt_or_gt_of_ne e with r|r
    · simp [abs_of_neg r,polarity,r,r.not_gt,e]
    simp [abs_of_pos r,polarity,r,e]
  rw [← h]
  exact tendsto_const_nhds.div l (abs_ne_zero.mpr e)
end

section
open MeasureTheory Filter Topology

theorem weak_gradient_modulus {d : ℕ} (hd : 0 < d) : modulusRule d := by
  intro f G h
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  have p (i) : 0 < δ i := by unfold δ; positivity
  have t : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := h.pack
  have hv : isWeakGradient v.fst v.snd := h.packed
  have q (i) := soft_facts (p i)
  have u (i) := hv.chain hd (q i).1 (q i).2.1 (q i).2.2.1
    (q i).2.2.2.1 (q i).2.2.2.2
  have m : Measurable polarity := Measurable.ite (measurableSet_Ioi (a:=(0:ℝ))) measurable_const (Measurable.ite (measurableSet_Iio (a:=(0:ℝ))) measurable_const measurable_const)
  have n : MemLp (fun x => polarity (f x) • G x) 2 (sigma d) := by
    refine h.2.1.mono ((m.comp_aemeasurable h.1.1.aemeasurable).aestronglyMeasurable.smul
      h.2.1.1) ?_
    filter_upwards with x
    unfold polarity
    split_ifs <;> simp
  refine chain_limit (v:=v) tendsto_const_nhds u
    (fun i x => (q i).2.2.2.1 _) (fun i x => smul_bound (q i).2.2.2.2 _ _)
    h.1.abs n ?_
  filter_upwards [h.1.coeFn_toLp,h.2.1.coeFn_toLp] with x hx j
  change v.fst x = f x at hx
  change v.snd x = G x at j
  rw [← hx,← j]
  exact ⟨(soft_limit t _).1,(soft_limit t _).2.smul tendsto_const_nhds⟩
end

end TiltedSphere
