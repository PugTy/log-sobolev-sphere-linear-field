import TiltedSphere.Analysis.Slices

/-! Signed pair interactions. Control centered exponential moments under external fields, propagate the entropy estimate through quadratic tilts, then diagonalize the interaction. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Function Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d N : ℕ}

def pairTerm (B : couplingMatrix N) (x : configuration d N) :=
  (∑ i, ∑ j, if i = j then 0 else B i j * ⟪(x i).val,(x j).val⟫)/2
def width (B : couplingMatrix N) :=
  let R := Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 =>
    ⟪v.val, WithLp.toLp 2 (B.mulVec v.val.ofLp)⟫
  sSup R - sInf R

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

def mg (μ : Measure (configuration d N)) (Y f : configuration d N → ℝ) (t : ℝ) :=
  ∫ x, Real.exp (t*Y x)*f x ∂μ
lemma mgD [IsFiniteMeasure μ] {Y : configuration d N → ℝ} (y : Continuous Y)
    (c : Continuous f) (t : ℝ) :
    HasDerivAt (mg μ Y f) (mg μ Y (Y*f) t) t := by
  let F := fun r x => Real.exp (r*Y x)*f x
  let G := fun r x => Real.exp (r*Y x)*(Y x*f x)
  have a (r) : Continuous (F r) := by unfold F; fun_prop
  have b : Continuous (uncurry G) := by unfold uncurry G; fun_prop
  obtain ⟨C,j⟩ := ((isCompact_Icc (a:=t-1) (b:=t+1)).prod
    (isCompact_univ (X:=configuration d N))).exists_bound_of_continuousOn b.continuousOn
  have w (x) (r) : HasDerivAt (fun s => F s x) (G r x) r := by
    simpa [F,G,mul_assoc] using (((hasDerivAt_id' r).mul_const (Y x)).exp.mul_const (f x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (x₀:=t) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (a r).aestronglyMeasurable)
    ((a t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (b.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x r hr => j (r,x) ⟨hr,trivial⟩)
    (integrable_const _) (ae_of_all _ fun x r _ => w x r)).2

structure JetS (F : ℝ → ℝ) (a b c : ℝ) : Prop where
  val0 : F 0 = a
  dif : ∃ G, (∀ t, HasDerivAt F (G t) t) ∧ G 0 = b ∧ HasDerivAt G c 0
def av (μ : Measure (configuration d N)) (f : configuration d N → ℝ) := ∫ x, f x ∂μ
lemma mgJet [IsFiniteMeasure μ] {Y : configuration d N → ℝ} (y : Continuous Y)
    (c : Continuous f) :
    JetS (mg μ Y f) (av μ f) (av μ (Y*f)) (av μ (Y^2*f)) := by
  refine ⟨by simp [mg,av],mg μ Y (Y*f),mgD y c,by simp [mg,av],?_⟩
  have l := mgD (μ:=μ) (f:=Y*f) y (y.mul c) 0
  rw [show mg μ Y (Y*(Y*f)) 0 = av μ (Y^2*f) by simp [mg,av,sq,mul_assoc]] at l
  exact l

lemma secondMax {F G : ℝ → ℝ} {a : ℝ} (m : IsLocalMax F 0)
    (h : ∀ t, HasDerivAt F (G t) t) (j : HasDerivAt G a 0) : a ≤ 0 := by
  by_contra! p
  have z : G 0 = 0 := m.hasDerivAt_eq_zero (h 0)
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < G t := by
    have l := j.tendsto_slope_zero_right
    filter_upwards [l.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with t ht pt
    have q : 0 < t := pt
    simp [z,smul_eq_mul,inv_pos.mpr q] at ht
    exact ht
  have b : ∀ᶠ x in 𝓝[>] (0:ℝ), F x ≤ F 0 := mem_nhdsWithin_of_mem_nhds m
  obtain ⟨x,v,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (e.and b)
  change 0 < x at v
  let y := x/2
  have r : 0 < y := by unfold y; linarith
  have u : y < x := by unfold y; linarith
  have hx : F y ≤ F 0 := (l ⟨r,u⟩).2
  obtain ⟨t,ht,w⟩ := exists_hasDerivAt_eq_slope F G r
    (fun s _ => (h s).continuousAt.continuousWithinAt) (fun s _ => h s)
  have q : 0 < G t := (l ⟨ht.1,ht.2.trans u⟩).1
  rw [w] at q
  exact q.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr r).le)

end

section
variable {F G : ℝ → ℝ} {a b c u v w : ℝ}

lemma JetS.scale (h : JetS F a b c) (r : ℝ) :
    JetS (fun t => r*F t) (r*a) (r*b) (r*c) := by
  obtain ⟨e,D,j,l,m⟩ := h
  exact ⟨by simp only [e],fun t => r*D t,fun t => (j t).const_mul r,
    by simp only [l],m.const_mul r⟩

lemma JetS.maximum (j : JetS F a b c) (h : IsLocalMax F 0) : b = 0 ∧ c ≤ 0 := by
  obtain ⟨_,D,p,e,l⟩ := j
  exact ⟨e.symm.trans (h.hasDerivAt_eq_zero (p 0)),secondMax h p l⟩

lemma leftSign (h : HasDerivAt F a 0) (p : ∀ᶠ t in 𝓝[<] (0:ℝ), F t ≤ F 0) :
    0 ≤ a := by
  apply ge_of_tendsto h.tendsto_slope_zero_left
  filter_upwards [p,self_mem_nhdsWithin] with t y l
  have z : t < 0 := l
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr z.le) (sub_nonpos.mpr y)

lemma onThree {configuration Y Z : Type} [TopologicalSpace configuration] [TopologicalSpace Y] [TopologicalSpace Z]
    {K : Set configuration} {T : Set Y} {B : Set Z} (k : IsCompact K) (t : IsCompact T) (b : IsCompact B)
    {x : configuration} {y : Y} {z : Z} (p : x ∈ K) (q : y ∈ T) (r : z ∈ B)
    (f : configuration → Y → Z → ℝ) (c : Continuous fun w : configuration × Y × Z => f w.1 w.2.1 w.2.2) :
    ∃ i ∈ K, ∃ j ∈ T, ∃ l ∈ B, ∀ u ∈ K, ∀ v ∈ T, ∀ w ∈ B, f u v w ≤ f i j l := by
  obtain ⟨⟨i,j,l⟩,⟨a,d,e⟩,m⟩ := (k.prod (t.prod b)).exists_isMaxOn
    ⟨(x,y,z),p,q,r⟩ c.continuousOn
  exact ⟨i,a,j,d,l,e,fun u h v g w s =>
    m (show (u,v,w) ∈ K ×ˢ T ×ˢ B from ⟨h,g,s⟩)⟩

lemma JetS.mul (h : JetS F a b c) (k : JetS G u v w) :
    JetS (fun t => F t*G t) (a*u) (b*u+a*v) (c*u+2*b*v+a*w) := by
  obtain ⟨e,D,j,l,m⟩ := h
  obtain ⟨f,H,n,r,s⟩ := k
  refine ⟨by simp only [e,f],fun t => D t*G t+F t*H t,fun t => (j t).mul (n t),
    by simp only [e,f,l,r],?_⟩
  have y := (m.mul (n 0)).add ((j 0).mul s)
  rw [e,f,l,r] at y
  convert y using 1
  ring

lemma JetS.log (h : JetS F a b c) (p : ∀ t, 0 < F t) :
    JetS (fun t => Real.log (F t)) (Real.log a) (b/a) (c/a-(b/a)^2) := by
  obtain ⟨e,D,j,k,l⟩ := h
  have z : a ≠ 0 := e ▸ (p 0).ne'
  refine ⟨by rw [e],fun t => D t/F t,fun t => (j t).log (p t).ne',by simp only [e,k],?_⟩
  have r := l.div (j 0) (p 0).ne'
  rw [k,e] at r
  convert r using 1
  field_simp

lemma JetS.sub (h : JetS F a b c) (k : JetS G u v w) :
    JetS (fun t => F t-G t) (a-u) (b-v) (c-w) := by
  obtain ⟨e,D,j,l,m⟩ := h
  obtain ⟨f,H,n,r,s⟩ := k
  exact ⟨by simp only [e,f],fun t => D t-H t,fun t => (j t).sub (n t),
    by simp only [l,r],m.sub s⟩

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma mgPos [IsProbabilityMeasure μ] {Y : configuration d N → ℝ} (y : Continuous Y)
    (p : good f) (t : ℝ) : 0 < mg μ Y f t := by
  apply spin_mass_pos
  exact ⟨(continuous_const.mul y).rexp.mul p.1,fun x => mul_pos (Real.exp_pos _) (p.2 x)⟩

abbrev Law (d N : ℕ) := ProbabilityMeasure (configuration d N)
def wtSign (μ : Measure (configuration d N)) (U : configuration d N → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (Real.exp (U x)/av μ (Real.exp ∘ U))
lemma wtAv [IsProbabilityMeasure μ] (c : Continuous U) (v : configuration d N → ℝ) :
    av (wtSign μ U) v = av μ ((Real.exp ∘ U)*v)/av μ (Real.exp ∘ U) := by
  have p : 0 < av μ (Real.exp ∘ U) := spin_mass_pos ⟨c.rexp,fun _ => Real.exp_pos _⟩
  unfold wtSign; unfold av at p ⊢
  rw [integral_withDensity_eq_integral_toReal_smul
    (c.rexp.div_const _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le),smul_eq_mul,Pi.mul_apply,comp_apply]
  ring

lemma wtProb [IsProbabilityMeasure μ] (c : Continuous U) : IsProbabilityMeasure (wtSign μ U) := by
  rw [isProbabilityMeasure_iff_real]
  have w := wtAv (μ:=μ) c 1
  rw [mul_one] at w
  have p : 0 < av μ (Real.exp ∘ U) := spin_mass_pos ⟨c.rexp,fun _ => Real.exp_pos _⟩
  rw [div_self p.ne'] at w
  simpa [av] using w

def shiftSign (P : Law d N) {V : configuration d N → ℝ} (v : Continuous V) : Law d N :=
  ⟨wtSign P V,wtProb v⟩

def pathS (P : Law d N) {Y : configuration d N → ℝ} (y : Continuous Y) (r : ℝ) :=
  shiftSign P (continuous_const (y:=r) |>.mul y)
lemma pathAv (P : Law d N) {Y : configuration d N → ℝ} (y : Continuous Y) (r : ℝ) (g : configuration d N → ℝ) :
    av (pathS P y r) g = mg P Y g r / mg P Y 1 r := by
  have e : mg P Y 1 r = av P (Real.exp ∘ fun x => r*Y x) := by simp [mg,av]
  rw [e]
  exact wtAv (continuous_const.mul y) g

def tiltedEnt (μ : Measure (configuration d N)) (f Y : configuration d N → ℝ) (t : ℝ) :=
  mg μ Y (xlog ∘ f) t-mg μ Y f t*(Real.log (mg μ Y f t)-Real.log (mg μ Y 1 t))
def deltaS (μ : Measure (configuration d N)) (f Y : configuration d N → ℝ) :=
  av μ (Y*f)/av μ f-av μ Y
def entLin (μ : Measure (configuration d N)) (f Y : configuration d N → ℝ) :=
  av μ (Y*(xlog ∘ f))-av μ (Y*f)*Real.log (av μ f)-av μ f*deltaS μ f Y
lemma entJet [IsProbabilityMeasure μ] {Y : configuration d N → ℝ} (y : Continuous Y)
    (p : good f) :
    JetS (tiltedEnt μ f Y) (prodEnt μ f) (entLin μ f Y)
      (entLin μ f (Y^2)-av μ f*(deltaS μ f Y)^2) := by
  have v : good (1 : configuration d N → ℝ) := ⟨continuous_const,fun _ => one_pos⟩
  have k := mgJet (μ:=μ) y p.1
  have l := (mgJet (μ:=μ) y v.1).log (mgPos y v)
  have w := (mgJet (μ:=μ) (f:=xlog ∘ f) y (Real.continuous_mul_log.comp p.1)).sub
    (k.mul ((k.log (mgPos y p)).sub l))
  have e : av μ (1 : configuration d N → ℝ) = 1 := by simp [av]
  simp only [e,mul_one,div_one,Real.log_one,sub_zero] at w
  have a : 0 < av μ f := spin_mass_pos p
  convert w using 1
  · unfold entLin deltaS; ring
  · unfold entLin deltaS; field_simp; ring

def center (μ : Measure (configuration d N)) (U : configuration d N → ℝ) :=
  Real.log (av μ (Real.exp ∘ U))-av μ U
def cenS (μ : Measure (configuration d N)) (U Y : configuration d N → ℝ) (r : ℝ) :=
  mg μ Y 1 r*(Real.log (mg μ Y (Real.exp ∘ U) r)-Real.log (mg μ Y 1 r))-mg μ Y U r
def cenLin (μ : Measure (configuration d N)) (U Y : configuration d N → ℝ) :=
  av μ Y*Real.log (av μ (Real.exp ∘ U))+deltaS μ (Real.exp ∘ U) Y-av μ (Y*U)
lemma cenJet [IsProbabilityMeasure μ] {Y : configuration d N → ℝ} (y : Continuous Y)
    (u : Continuous U) :
    JetS (cenS μ U Y) (center μ U) (cenLin μ U Y)
      (cenLin μ U (Y^2)-(deltaS μ (Real.exp ∘ U) Y)^2) := by
  have v : good (1 : configuration d N → ℝ) := ⟨continuous_const,fun _ => one_pos⟩
  have p : good (Real.exp ∘ U) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have l := mgJet (μ:=μ) y v.1
  have k := (mgJet (μ:=μ) y p.1).log (mgPos y p)
  have w := (l.mul (k.sub (l.log (mgPos y v)))).sub (mgJet (μ:=μ) y u)
  have e : av μ (1 : configuration d N → ℝ) = 1 := by simp [av]
  simp only [e,mul_one,one_mul,div_one,Real.log_one,sub_zero] at w
  convert w using 1
  unfold cenLin deltaS
  ring

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

def rawS (P : Law d N) (H : Law d N → ℝ) (y : Continuous Y) (r : ℝ) :=
  mg P Y 1 r*H (pathS P y r)
lemma rawCenter (u : Continuous U) (y : Continuous Y) :
    rawS P (fun Q => center Q U) y = cenS P U Y := by
  funext r
  have a := mgPos (μ:=(P : Measure (configuration d N))) y
    (f:=Real.exp ∘ U) ⟨u.rexp,fun _ => Real.exp_pos _⟩ r
  have b := mgPos (μ:=(P : Measure (configuration d N))) y
    (f:=1) ⟨continuous_const,fun _ => one_pos⟩ r
  simp only [rawS,center,cenS]
  rw [pathAv,pathAv,Real.log_div a.ne' b.ne',mul_sub,mul_div_cancel₀ _ b.ne']

end

section
variable {F G : ℝ → ℝ} {a b c u v w : ℝ}

lemma JetS.first (j : JetS F a b c) : HasDerivAt F b 0 := by
  obtain ⟨_,D,p,e,_⟩ := j
  exact e ▸ p 0

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

def scoreS (A : ℝ) (H : Law d N → ℝ) (g : configuration d N → ℝ) (Q : Law d N) :=
  A*H Q-av Q g
def slopeS (P : Law d N) (A M : ℝ) (J : (configuration d N → ℝ) → ℝ) (g Y : configuration d N → ℝ) :=
  A*J Y-av P (Y*g)-M*av P Y
lemma gapJet {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ}
    (c : Continuous g) (y : Continuous Y) (A : ℝ)
    (j : JetS (rawS P H y) (H P) (J Y) (J (Y^2)-D Y)) :
    JetS (fun r => mg P Y 1 r*(scoreS A H g (pathS P y r)-scoreS A H g P)) 0
      (slopeS P A (scoreS A H g P) J g Y)
      (slopeS P A (scoreS A H g P) J g (Y^2)-A*D Y) := by
  have v : good (1 : configuration d N → ℝ) := ⟨continuous_const,fun _ => one_pos⟩
  have k := ((j.scale A).sub (mgJet (μ:=(P : Measure (configuration d N))) y c)).sub ((mgJet (μ:=(P : Measure (configuration d N))) y v.1).scale (scoreS A H g P))
  have e : av P (1 : configuration d N → ℝ) = 1 := by simp [av]
  simp only [e,mul_one] at k
  convert k using 1
  · funext r
    simp only [scoreS,rawS,pathAv]
    have b := mgPos (μ:=(P : Measure (configuration d N))) y v r
    field_simp
  · unfold scoreS; ring
  · unfold slopeS; ring

end

end TiltedSphere.Spin
