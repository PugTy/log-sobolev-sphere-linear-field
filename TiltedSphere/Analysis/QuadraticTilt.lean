import TiltedSphere.Analysis.TiltVariation

/-! Propagate centered exponential and entropy bounds by the maximum principle. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Function Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d N : ℕ}

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}

lemma timeSlope (c : Continuous g) (y : Continuous Y)
    (j : JetS (rawS P H y) (H P) (J Y) (J (Y^2)-D Y))
    (h : ∀ᶠ r in 𝓝[<] (0:ℝ), scoreS (A-2*r) H g (pathS P y r) ≤ scoreS A H g P+ε*r) :
    2*H P+ε ≤ slopeS P A (scoreS A H g P) J g Y := by
  have v : good (1 : configuration d N → ℝ) := ⟨continuous_const,fun _ => one_pos⟩
  have k := mgJet (μ:=(P : Measure (configuration d N))) y v.1
  have e : av P (1 : configuration d N → ℝ) = 1 := by simp [av]
  have z := gapJet (D:=D) (J:=J) c y A j
  have l := z.first.sub ((hasDerivAt_id' (0:ℝ)).mul
    ((j.first.const_mul 2).add (k.first.const_mul ε)))
  simp only [Pi.add_apply,j.val0,k.val0,e,zero_mul,add_zero,one_mul,mul_one] at l
  apply sub_nonneg.mp
  apply leftSign l
  filter_upwards [h] with r hr
  have b := mgPos (μ:=(P : Measure (configuration d N))) y v r
  have w := mul_le_mul_of_nonneg_left hr b.le
  have e0 : mg P Y 1 0*(scoreS A H g (pathS P y 0)-scoreS A H g P) = 0 := z.val0
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,e0,zero_mul,sub_zero]
  unfold scoreS at w
  simp only [scoreS,rawS]
  linarith

lemma spaceSlope (c : Continuous g) (y : Continuous Y)
    (j : JetS (rawS P H y) (H P) (J Y) (J (Y^2)-D Y))
    (h : ∀ r, scoreS A H g (pathS P y r) ≤ scoreS A H g P) :
    slopeS P A (scoreS A H g P) J g (Y^2) ≤ A*D Y := by
  have z := gapJet (D:=D) (J:=J) c y A j
  apply sub_nonpos.mp
  apply And.right ∘ z.maximum
  apply Eventually.of_forall
  intro r
  change _ ≤ mg P Y 1 0*(scoreS A H g (pathS P y 0)-scoreS A H g P)
  rw [z.val0]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mgPos y ⟨continuous_const,fun _ => one_pos⟩ r).le (sub_nonpos.mpr (h r))

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

def sqSum (L : I → configuration d N → ℝ) : configuration d N → ℝ := fun x => ∑ i, (L i x)^2
def traces (L : I → configuration d N → ℝ) (J : (configuration d N → ℝ) → ℝ) :=
  J (sqSum L) = ∑ i, J (L i ^ 2)
lemma avTrace (P : Law d N) (l : ∀ i, Continuous (L i)) (c : Continuous g) :
    traces L (fun Y => av P (Y*g)) := by
  simp only [traces,av,Pi.mul_apply,Pi.pow_apply,sqSum,Finset.sum_mul]
  exact integral_finset_sum _ (fun i _ =>
    (((l i).pow 2).mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma signPrinciple (l : ∀ i, Continuous (L i)) (c : Continuous g)
    (j : ∀ {V} (v : Continuous V), JetS (rawS P H v) (H P) (J V) (J (V^2)-D V))
    (a : traces L J)
    (s : ∀ i r, scoreS A H g (pathS P (l i) r) ≤ scoreS A H g P)
    (q : Continuous (sqSum L))
    (t : ∀ᶠ r in 𝓝[<] (0:ℝ), scoreS (A-2*r) H g (pathS P q r) ≤ scoreS A H g P+ε*r) :
    2*H P+ε ≤ A*∑ i, D (L i) := by
  have b : traces L (av P) := by
    simpa only [mul_one] using avTrace P l (g:=1) continuous_const
  have e := avTrace P l c
  unfold traces at a b e
  apply (timeSlope (J:=J) (D:=D) c q (j q) t).trans
  unfold slopeS
  simp only [a,b,e]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => spaceSlope (J:=J) (D:=D) c (l i) (j _) (s i)

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma avJoint {T : Type} [TopologicalSpace T] {P : T → Law d N}
    (p : Continuous P) {F : T → configuration d N → ℝ} (c : Continuous (uncurry F)) :
    Continuous fun t => av (P t) (F t) := by
  letI : Nonempty (configuration d N) := ⟨fun _ => pole d⟩
  let G := (⟨uncurry F,c⟩ : C(T × configuration d N,ℝ)).curry
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h : Tendsto (fun u => av (P u) (F t)) (𝓝 t) (𝓝 (av (P t) (F t))) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (G t)).comp p).continuousAt
  have b : Tendsto (fun u => ‖G u-G t‖) (𝓝 t) (𝓝 0) := by
    simpa using (G.continuous.continuousAt (x:=t)).tendsto.sub_const (G t) |>.norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using h.sub b) (by simpa using h.add b) ?_ ?_
  all_goals
    intro u
    have i (w : T) : Integrable (F w) (P u : Measure _) :=
      (G w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have z := norm_integral_le_of_norm_le_const (μ:=(P u : Measure _))
      (f:=fun x => F u x-F t x) (ae_of_all _ (G u-G t).norm_coe_le_norm)
    rw [integral_sub (i u) (i t), Real.norm_eq_abs] at z
    simp at z
    unfold av
    linarith [abs_le.mp z]

lemma shiftC {T : Type} [TopologicalSpace T] {P : T → Law d N}
    (p : Continuous P) {V : T → configuration d N → ℝ} (c : Continuous (uncurry V))
    (v : ∀ t, Continuous (V t)) :
    Continuous fun t => shiftSign (P t) (v t) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  erw [show (fun t => av (wtSign (P t) (V t)) F) = (fun t => av (P t) ((Real.exp ∘ V t)*⇑F)/av (P t) (Real.exp ∘ V t)) from funext fun t => wtAv (v t) F]
  exact (avJoint (F:=fun t => (Real.exp ∘ V t)*⇑F) p (c.rexp.mul (F.continuous.comp continuous_snd))).div (avJoint (F:=fun t => Real.exp ∘ V t) p c.rexp)
    fun t => (spin_mass_pos (μ:=(P t : Measure (configuration d N))) (f:=Real.exp ∘ V t)
      ⟨(v t).rexp,fun _ => Real.exp_pos _⟩).ne'

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

lemma lawExt {Q : Law d N} (h : ∀ g : configuration d N → ℝ, av P g = av Q g) : P = Q := by
  have e : P.toFiniteMeasure = Q.toFiniteMeasure :=
    FiniteMeasure.ext_of_forall_integral_eq fun f => h f
  exact Subtype.ext (congrArg (fun m : FiniteMeasure (configuration d N) => m.val) e)

lemma shiftAdd (P : Law d N) (u : Continuous U) (y : Continuous Y) :
    shiftSign (shiftSign P u) y = shiftSign P (u.add y) := by
  apply lawExt
  intro g
  change av (wtSign (wtSign P U) Y) g = av (wtSign P (U+Y)) g
  letI : IsProbabilityMeasure (wtSign P U) := wtProb u
  rw [wtAv y,wtAv u,wtAv u,wtAv (U:=U+Y) (u.add y)]
  have a : 0 < av P (Real.exp ∘ U) := spin_mass_pos ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have e : Real.exp ∘ (U+Y) = (Real.exp ∘ U)*(Real.exp ∘ Y) := by
    ext x; simp [Real.exp_add]
  rw [e,← mul_assoc,div_div_div_cancel_right₀ a.ne']

lemma pathZero (P : Law d N) (y : Continuous Y) : pathS P y 0 = P := by
  apply lawExt
  intro g
  rw [pathAv]
  simp [mg,av]

lemma pathOps (P : Law d N) (u : Continuous U) (y : Continuous Y) (t r : ℝ) :
    pathS (pathS P u t) u r = pathS P u (t+r) ∧
    pathS (pathS P u t) y r = pathS (pathS P y r) u t := by
  have ambientSpace {V W : configuration d N → ℝ} {a : Continuous V} {b : Continuous W} (e : V = W) : shiftSign P a = shiftSign P b := by subst W; rfl
  unfold pathS
  rw [shiftAdd,shiftAdd,shiftAdd]
  constructor
  · have h : (fun x => t*U x) + (fun x => r*U x) = fun x => (t+r)*U x := by
      ext x; simp [add_mul]
    apply ambientSpace
    exact h
  · apply ambientSpace
    ext x; exact add_comm _ _

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma traceBoth (P : Law d N) (l : ∀ i, Continuous (L i)) (u : Continuous U) (p : good f) :
    traces L (cenLin P U) ∧ traces L (entLin P f) := by
  have a : traces L (av P) := by
    simpa only [mul_one] using avTrace P l (g:=1) continuous_const
  have b := avTrace P l (g:=Real.exp ∘ U) u.rexp
  have c := avTrace P l u
  have e := avTrace P l p.1
  have w := avTrace P l (g:=xlog ∘ f) (Real.continuous_mul_log.comp p.1)
  unfold traces at *
  simp only [cenLin,entLin,deltaS,a,b,c,e,w,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_div,Finset.sum_mul,← Finset.mul_sum,true_and]

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

lemma rawEntropy (p : good f) (y : Continuous Y) :
    rawS P (fun Q => prodEnt Q f) y = tiltedEnt P f Y := by
  funext r
  have a := mgPos (μ:=(P : Measure (configuration d N))) y p r
  have b := mgPos (μ:=(P : Measure (configuration d N))) y
    (f:=1) ⟨continuous_const,fun _ => one_pos⟩ r
  change mg P Y 1 r*(av (pathS P y r) (xlog ∘ f)-av (pathS P y r) f*
    Real.log (av (pathS P y r) f)) = _
  rw [pathAv,pathAv,Real.log_div a.ne' b.ne',mul_sub,mul_div_cancel₀ _ b.ne',
    ← mul_assoc,mul_div_cancel₀ _ b.ne']
  rfl

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

def stableS (K : Set (Law d N)) (l : ∀ i, Continuous (L i)) :=
  ∀ P ∈ K, ∀ i r, pathS P (l i) r ∈ K
lemma signAtMax {K : Set (Law d N)} {t a : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS K l) (p : P ∈ K)
    (ht : 0 < t) (u : t ≤ 1/2) (c : Continuous g)
    (j : ∀ {V} (v : Continuous V), JetS (rawS (pathS P q t) H v)
      (H (pathS P q t)) (J V) (J (V^2)-D V)) (b : traces L J)
    (h : ∀ Q ∈ K, ∀ s ∈ Icc (0:ℝ) (1/2),
      scoreS (a-2*s) H g (pathS Q q s)-ε*s ≤ scoreS (a-2*t) H g (pathS P q t)-ε*t) :
    2*H (pathS P q t)+ε ≤ (a-2*t)*∑ i, D (L i) := by
  refine signPrinciple (J:=J) l c j b ?_ q ?_
  · intro i r
    rw [(pathOps P q (l i) t r).2]
    exact (sub_le_sub_iff_right _).mp (h _ (k P p i r) t ⟨ht.le,u⟩)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show -t < 0 by linarith))] with r hr w
    change r < 0 at hr
    change -t < r at w
    rw [(pathOps P q q t r).1,show a-2*t-2*r = a-2*(t+r) by ring]
    linarith [h P p (t+r) ⟨by linarith,by linarith⟩]

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

lemma pathCSign (y : Continuous Y) :
    Continuous (fun z : Law d N × ℝ => pathS z.1 y z.2) := by
  apply shiftC (V:=fun z x => z.2*Y x) continuous_fst
  unfold uncurry
  fun_prop

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma signDual (P : Law d N) (p : good f) (u : Continuous U) :
    av P f*(deltaS P f U-center P U) ≤ prodEnt P f := by
  let m := av P f
  let z := av P (Real.exp ∘ U)
  have a : 0 < m := spin_mass_pos p
  have b : 0 < z := spin_mass_pos ⟨u.rexp,fun _ => Real.exp_pos _⟩
  let G := fun x => (m/z)*Real.exp (U x)
  have q : good G := ⟨continuous_const.mul u.rexp,fun _ => mul_pos (div_pos a b) (Real.exp_pos _)⟩
  have e : av P f = av P G := by
    unfold G av
    rw [integral_const_mul]
    exact (div_mul_cancel₀ m b.ne').symm
  have h := spin_kl (μ:=(P : Measure (configuration d N))) p q e
  have w (x) : f x * Real.log (G x) = f x*Real.log (m/z)+(U*f) x := by
    unfold G
    rw [Real.log_mul (div_pos a b).ne' (Real.exp_pos _).ne',Real.log_exp,Pi.mul_apply]
    ring
  simp_rw [w] at h
  have i {v : configuration d N → ℝ} (l : Continuous v) : Integrable v (P : Measure (configuration d N)) :=
    l.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  erw [integral_add (i (p.1.mul (continuous_const (y:=Real.log (m/z))))) (i (u.mul p.1)),integral_mul_const,
    Real.log_div a.ne' b.ne'] at h
  change m*(av P (U*f)/m-av P U-(Real.log z-av P U)) ≤ raw P f-m*Real.log m
  rw [sub_sub_sub_cancel_right,mul_sub,mul_div_cancel₀ _ a.ne']
  change m*(Real.log m-Real.log z)+av P (U*f) ≤ raw P f at h
  linarith

def linS (L : I → configuration d N → ℝ) (v : I → ℝ) (x : configuration d N) := ∑ i, v i*L i x
def penS (v : I → ℝ) := (∑ i, (v i)^2)/2
lemma deltaLin (P : Law d N) (l : ∀ i, Continuous (L i)) (p : good f) (v : I → ℝ) :
    deltaS P f (linS L v) = ∑ i, v i*deltaS P f (L i) := by
  have h {w : configuration d N → ℝ} (c : Continuous w) :
      av P (linS L v*w) = ∑ i, v i*av P (L i*w) := by
    simp only [av,Pi.mul_apply,linS,Finset.sum_mul,mul_assoc]
    rw [integral_finset_sum _ (fun i _ =>
      ((continuous_const (y:=v i)).mul ((l i).mul c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const_mul]
  have e : av P (linS L v) = ∑ i, v i*av P (L i) := by
    simpa only [mul_one] using h (w:=1) continuous_const
  simp only [deltaS,h p.1,e,mul_sub,Finset.sum_sub_distrib,Finset.sum_div,mul_div_assoc]

def testBox (L : I → configuration d N → ℝ) (a : ℝ) : Set (I → ℝ) :=
  {v | ∃ (t : ℝ), t ∈ Icc (0:ℝ) (1/2) ∧ ∃ P Q : Law d N,
    v = fun i => (a-2*t)*(av Q (L i)-av P (L i))}
omit [Fintype I] in
lemma boxCompact (l : ∀ i, Continuous (L i)) (a : ℝ) : IsCompact (testBox L a) := by
  let F := fun z : ℝ × Law d N × Law d N =>
    fun i => (a-2*z.1)*(av z.2.2 (L i)-av z.2.1 (L i))
  have c : Continuous F := by
    refine continuous_pi fun i => ?_
    have h : Continuous (fun P : Law d N => av P (L i)) :=
      ProbabilityMeasure.continuous_integral_continuousMap (⟨L i,l i⟩ : C(configuration d N,ℝ))
    exact (continuous_const.sub (continuous_const.mul continuous_fst)).mul
      ((h.comp continuous_snd.snd).sub (h.comp continuous_snd.fst))
  have e : testBox L a = F '' (Icc 0 (1/2) ×ˢ univ) := by
    ext v
    constructor
    · rintro ⟨t,h,P,Q,rfl⟩; exact ⟨(t,P,Q),⟨h,trivial⟩,rfl⟩
    · rintro ⟨⟨t,P,Q⟩,h,rfl⟩; exact ⟨t,h.1,P,Q,rfl⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_univ).image c

omit [Fintype I] in
lemma boxMem (P : Law d N) (p : good f) (L : I → configuration d N → ℝ)
    {t : ℝ} (a : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (fun i => (a-2*t)*deltaS P f (L i)) ∈ testBox L a := by
  have c : Continuous (Real.log ∘ f) := p.1.log fun x => (p.2 x).ne'
  refine ⟨t,ht,P,shiftSign P c,?_⟩
  have e : Real.exp ∘ Real.log ∘ f = f := funext fun x => Real.exp_log (p.2 x)
  funext i
  have h : av (shiftSign P c) (L i) = av P (L i*f)/av P f := by
    change av (wtSign P (Real.log ∘ f)) (L i) = _
    rw [wtAv c,e,mul_comm]
  simp only [h,deltaS]

lemma penUnique (A : ℝ) (v w : I → ℝ)
    (h : A*(∑ i, A*w i*w i)-penS (fun i => A*w i) ≤ A*(∑ i, v i*w i)-penS v) :
    (fun i => A*w i) = v := by
  have b : (∑ i, (A*w i-v i)^2) ≤ 0 := by
    have e : (∑ i, (A*w i-v i)^2) =
        (∑ i, (A*w i)^2) - 2*A*(∑ i, v i*w i) + (∑ i, (v i)^2) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have j : A*(∑ i, A*w i*w i) = ∑ i, (A*w i)^2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    unfold penS at h
    linarith
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (f:=fun i => (A*w i-v i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans b) (sq_nonneg _)))

lemma dualEq (P : Law d N) (u : Continuous U) :
    av P (Real.exp ∘ U)*(deltaS P (Real.exp ∘ U) U-center P U) =
      prodEnt P (Real.exp ∘ U) := by
  have b : 0 < av P (Real.exp ∘ U) := spin_mass_pos ⟨u.rexp,fun _ => Real.exp_pos _⟩
  unfold deltaS center
  rw [sub_sub_sub_cancel_right,mul_sub,mul_div_cancel₀ _ b.ne']
  simp [av,prodEnt,Real.log_exp,mul_comm]

lemma centerSupport (P : Law d N) (u : Continuous U) (v : Continuous Y) :
    center P U + deltaS P (Real.exp ∘ U) Y - deltaS P (Real.exp ∘ U) U ≤ center P Y := by
  have p : good (Real.exp ∘ U) := ⟨u.rexp,fun _ => Real.exp_pos _⟩
  have h := signDual P p v
  rw [← dualEq P u] at h
  have b : 0 < av P (Real.exp ∘ U) := spin_mass_pos p
  linarith [(mul_le_mul_iff_right₀ b).mp h]

def defect (P : Law d N) (L : I → configuration d N → ℝ) (A : ℝ) (v : I → ℝ) :=
  A*center P (linS L v)-penS v
lemma centerOpt (P : Law d N) (l : ∀ i, Continuous (L i))
    {a t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (ha : 0 < a-2*t) (v : I → ℝ)
    (h : ∀ w ∈ testBox L a, defect P L (a-2*t) w ≤ defect P L (a-2*t) v) :
    (fun i => (a-2*t)*deltaS P (Real.exp ∘ linS L v) (L i)) = v := by
  have c (z : I → ℝ) : Continuous (linS L z) := by unfold linS; fun_prop
  have p : good (Real.exp ∘ linS L v) := ⟨(c v).rexp,fun _ => Real.exp_pos _⟩
  let w := fun i => (a-2*t)*deltaS P (Real.exp ∘ linS L v) (L i)
  have b := h w (boxMem P p L a ht)
  have m := centerSupport P (c v) (c w)
  rw [deltaLin P l p,deltaLin P l p] at m
  unfold defect at b
  apply penUnique
  unfold w at b m
  linarith [mul_le_mul_of_nonneg_left m ha.le]

lemma noPeak {K : Set (Law d N)} {a t : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS K l) (p : P ∈ K) (ha : 1 < a)
    (ht : 0 < t) (u : t ≤ 1/2) {v : I → ℝ} (hv : v ∈ testBox L a)
    (h : ∀ Q ∈ K, ∀ s ∈ Icc (0:ℝ) (1/2), ∀ w ∈ testBox L a,
      defect (pathS Q q s) L (a-2*s) w ≤ defect (pathS P q t) L (a-2*t) v) :
    defect (pathS P q t) L (a-2*t) v ≤ 0 := by
  let R := pathS P q t
  let U := linS L v
  have c : Continuous U := by unfold U linS; fun_prop
  let J := cenLin R U
  let D := fun Y => (deltaS R (Real.exp ∘ U) Y)^2
  have x : 0 < a-2*t := by linarith
  have e := centerOpt R l ⟨ht.le,u⟩ x v (h P p t ⟨ht.le,u⟩)
  have b := signAtMax (H:=fun Q => center Q U) (J:=J) (D:=D) (a:=a) (ε:=0)
    (g:=0) l q k p ht u continuous_const (fun {V} y => by rw [rawCenter c]; exact cenJet y c)
    (traceBoth R l c (f:=1) ⟨continuous_const,fun _ => one_pos⟩).1
    (fun Q r s z => by
      have m := h Q r s z v hv
      simpa [scoreS,defect,U,av] using m)
  have m : penS v = (a-2*t)^2*(∑ i, D (L i))/2 := by
    conv => lhs; rw [← e]
    simp only [penS,D,U,mul_pow,Finset.mul_sum]
  change 2*center R U+0 ≤ _ at b
  change (a-2*t)*center R U-penS v ≤ 0
  rw [m]
  linarith [mul_le_mul_of_nonneg_left b x.le]

lemma defectC (l : ∀ i, Continuous (L i)) :
    Continuous (fun z : Law d N × ℝ × (I → ℝ) => defect z.1 L z.2.1 z.2.2) := by
  let V := fun z : Law d N × ℝ × (I → ℝ) => linS L z.2.2
  have c : Continuous (uncurry V) := by unfold uncurry V linS; fun_prop
  have h (z) : Continuous (V z) := c.comp (continuous_const.prodMk continuous_id)
  have p (z : Law d N × ℝ × (I → ℝ)) : av z.1 (Real.exp ∘ V z) ≠ 0 :=
    (spin_mass_pos (μ:=(z.1 : Measure (configuration d N))) (f:=Real.exp ∘ V z)
      ⟨(h z).rexp,fun _ => Real.exp_pos _⟩).ne'
  have a := (avJoint (F:=fun z => Real.exp ∘ V z) continuous_fst c.rexp).log p
  have b := avJoint (F:=V) continuous_fst c
  exact (continuous_snd.fst.mul (a.sub b)).sub
    (show Continuous (fun z : Law d N × ℝ × (I → ℝ) => penS z.2.2) by unfold penS; fun_prop)

set_option maxHeartbeats 800000 in
lemma propagateSign {K : Set (Law d N)} {a : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS K l) (ck : IsCompact K) (ha : 1 < a)
    (b : ∀ Q ∈ K, ∀ w, defect Q L a w ≤ 0)
    (p : P ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) {v : I → ℝ} (hv : v ∈ testBox L a) :
    defect (pathS P q t) L (a-2*t) v ≤ 0 := by
  let F := fun z : Law d N × ℝ × (I → ℝ) =>
    defect (pathS z.1 q z.2.1) L (a-2*z.2.1) z.2.2
  have c : Continuous F := (defectC l).comp
    (((pathCSign q).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((continuous_const.sub (continuous_const.mul continuous_snd.fst)).prodMk continuous_snd.snd))
  obtain ⟨Q,r,s,j,w,y,m⟩ := onThree ck isCompact_Icc (boxCompact l a) p ht hv
    (fun R u x => defect (pathS R q u) L (a-2*u) x) c
  apply (m P p t ht v hv).trans
  rcases j.1.eq_or_lt with e|e
  · rw [← e,pathZero,mul_zero,sub_zero]
    exact b Q r w
  exact noPeak l q k r ha e j.2 y m

lemma signTransport (P : Law d N) (l : ∀ i, Continuous (L i)) (p : good f)
    (a t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) (ha : 0 < a-2*t)
    (h : ∀ v ∈ testBox L a, defect P L (a-2*t) v ≤ 0) :
    (a-2*t)*(∑ i, av P f*(deltaS P f (L i))^2) ≤ 2*prodEnt P f := by
  let v := fun i => (a-2*t)*deltaS P f (L i)
  have c : Continuous (linS L v) := by unfold linS; fun_prop
  have b := h v (boxMem P p L a ht)
  have j := signDual P p c
  rw [deltaLin P l p] at j
  let unitSphere := ∑ i, (deltaS P f (L i))^2
  have e : penS v = (a-2*t)^2*unitSphere/2 := by simp only [v,penS,unitSphere,mul_pow,Finset.mul_sum]
  have z : (∑ i, v i*deltaS P f (L i)) = (a-2*t)*unitSphere := by
    simp only [v,unitSphere,Finset.mul_sum,sq,mul_assoc]
  unfold defect at b
  rw [e] at b
  have w : center P (linS L v) ≤ (a-2*t)*unitSphere/2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith
  rw [z] at j
  rw [← Finset.mul_sum]
  change (a-2*t)*(av P f*unitSphere) ≤ _
  have m : 0 < av P f := spin_mass_pos p
  linarith [mul_le_mul_of_nonneg_left w m.le]

lemma scoreC (p : good f) (c : Continuous g) :
    Continuous (fun z : Law d N × ℝ => scoreS z.2 (fun Q => prodEnt Q f) g z.1) := by
  have h {w : configuration d N → ℝ} (j : Continuous w) :
      Continuous (fun z : Law d N × ℝ => av z.1 w) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨w,j⟩ : C(configuration d N,ℝ))).comp continuous_fst
  exact (continuous_snd.mul ((h (w:=xlog ∘ f) (Real.continuous_mul_log.comp p.1)).sub
    (Real.continuous_mul_log.comp (h p.1)))).sub (h c)

lemma entropyPeak {K : Set (Law d N)} {a t : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS K l) (ck : IsCompact K) (ha : 1 < a)
    (b : ∀ Q ∈ K, ∀ w, defect Q L a w ≤ 0) (p : P ∈ K)
    (ht : 0 < t) (u : t ≤ 1/2) (w : good f) (c : Continuous g)
    (h : ∀ Q ∈ K, ∀ s ∈ Icc (0:ℝ) (1/2),
      scoreS (a-2*s) (fun R => prodEnt R f) g (pathS Q q s)-ε*s ≤
      scoreS (a-2*t) (fun R => prodEnt R f) g (pathS P q t)-ε*t) :
    ε ≤ 0 := by
  let R := pathS P q t
  let J := entLin R f
  let D := fun Y => av R f*(deltaS R f Y)^2
  have x := signAtMax (H:=fun Q => prodEnt Q f) (J:=J) (D:=D) l q k p ht u c
    (fun {V} y => by rw [rawEntropy w]; exact entJet y w)
    (traceBoth R l w.1 w).2 h
  have y := signTransport R l w a t ⟨ht.le,u⟩ (by linarith)
    fun _ hv => propagateSign l q k ck ha b p ⟨ht.le,u⟩ hv
  exact (add_le_iff_nonpos_right _).mp (x.trans y)

set_option maxHeartbeats 600000 in
theorem quadraticEntropy {K : Set (Law d N)} {a : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS K l) (ck : IsCompact K) (ha : 1 < a)
    (b : ∀ Q ∈ K, ∀ w, defect Q L a w ≤ 0) (p : P ∈ K)
    (w : good f) (c : Continuous g) (e : ∀ Q ∈ K, a*prodEnt Q f ≤ av Q g) :
    (a-1)*prodEnt (pathS P q (1/2)) f ≤ av (pathS P q (1/2)) g := by
  by_contra! h
  let H := fun R : Law d N => prodEnt R f
  let ε := scoreS (a-1) H g (pathS P q (1/2))
  have j : 0 < ε := sub_pos.mpr h
  let F := fun z : Law d N × ℝ => scoreS (a-2*z.2) H g (pathS z.1 q z.2)-ε*z.2
  have v : Continuous F := ((scoreC w c).comp ((pathCSign q).prodMk
    (continuous_const.sub (continuous_const.mul continuous_snd)))).sub
    (continuous_const.mul continuous_snd)
  have ht : (1/2:ℝ) ∈ Icc 0 (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨Q,r,t,u,_,_,m⟩ := onThree ck isCompact_Icc isCompact_univ p ht
    (mem_univ ()) (fun R s _ => F (R,s)) (v.comp (continuous_fst.prodMk continuous_snd.fst))
  rcases u.1.eq_or_lt with y|y
  · have x := m P p (1/2) ht () trivial
    change scoreS (a-2*(1/2)) H g (pathS P q (1/2))-ε*(1/2) ≤
      scoreS (a-2*t) H g (pathS Q q t)-ε*t at x
    rw [← y,pathZero,mul_zero,sub_zero,mul_zero,sub_zero,show (2:ℝ)*(1/2)=1 by norm_num] at x
    change ε-ε*(1/2) ≤ a*prodEnt Q f-av Q g at x
    linarith [e Q r]
  exact j.not_ge (entropyPeak (ε:=ε) l q k ck ha b r y u.2 w c
    fun R i s z => m R i s z () trivial)

end

end TiltedSphere.Spin
