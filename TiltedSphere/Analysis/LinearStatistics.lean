import TiltedSphere.Analysis.QuadraticTilt

/-! Reverse a linear tilt and apply entropy factorization to bound its centered log integral. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Function Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d N : ℕ}

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {Y : configuration d N → ℝ} {h : Fin N → configuration d N → ambientSpace d} {b : ℝ} {w : Fin N → ambientSpace d}

def revS (Y : configuration d N → ℝ) (x : configuration d N) := Real.exp (-Y x)
lemma reverseAv (u : Continuous U) (y : Continuous Y) (g : configuration d N → ℝ) :
    av (gibbs (U+Y)) (revS Y*g) = (av (gibbs U) (Real.exp ∘ Y))⁻¹*av (gibbs U) g := by
  unfold av
  rw [gibbs_int (U:=U+Y) (u.add y),gibbs_int u,gibbs_int u]
  have e (x) : Real.exp ((U+Y) x)*(revS Y*g) x = Real.exp (U x)*g x := by
    simp only [Pi.mul_apply,revS,Pi.add_apply,← mul_assoc,← Real.exp_add,add_neg_cancel_right]
  have a : (∫ x, Real.exp (U x)*(Real.exp ∘ Y) x ∂base d N) = part (U+Y) := by
    simp only [part,Pi.add_apply,Real.exp_add,comp_apply]
  simp_rw [e,a]
  have p := part_pos u
  have q := part_pos (U:=U+Y) (u.add y)
  field_simp

lemma reverseEnt (u : Continuous U) (y : Continuous Y) :
    prodEnt (gibbs (U+Y)) (revS Y) =
      (av (gibbs U) (Real.exp ∘ Y))⁻¹*center (gibbs U) Y := by
  letI := gibbs_prob u
  have a := reverseAv u y 1
  have b : av (gibbs U) (1 : configuration d N → ℝ) = 1 := by simp [av]
  rw [b,mul_one,mul_one] at a
  change av (gibbs (U+Y)) (revS Y*(Real.log ∘ revS Y)) -
    av (gibbs (U+Y)) (revS Y)*Real.log (av (gibbs (U+Y)) (revS Y)) = _
  rw [reverseAv u y,a,Real.log_inv]
  have z : av (gibbs U) (Real.log ∘ revS Y) = -av (gibbs U) Y := by
    simp [av,revS,integral_neg]
  rw [z]
  unfold center
  ring

lemma reverseDrop (u : Continuous U) (y : Continuous Y) (i : Fin N) :
    prodEnt (gibbs (U+Y)) (revS Y) -
      prodEnt (gibbs (U+Y)) (conditional (U+Y) (revS Y) i) =
    (av (gibbs U) (Real.exp ∘ Y))⁻¹*
      (av (gibbs U) (Real.log ∘ conditional U (Real.exp ∘ Y) i)-av (gibbs U) Y) := by
  have v : Continuous (U+Y) := u.add y
  have p : good (revS Y) := ⟨y.neg.rexp,fun _ => Real.exp_pos _⟩
  let G := conditional (U+Y) (revS Y) i
  have q : good G := cond_good v p i
  have k := tower v p i (g:=Real.log ∘ G) (q.1.log fun x => (q.2 x).ne')
    (fun x s => congrArg Real.log (cond_fix (U+Y) (revS Y) i x s))
  have m : Real.log ∘ G = -(Real.log ∘ conditional U (Real.exp ∘ Y) i) := by
    funext x
    have e : G x = (conditional U (Real.exp ∘ Y) i x)⁻¹ := by
      unfold G conditional
      simp only [revS,comp_apply,Pi.add_apply,← Real.exp_add,add_neg_cancel_right,inv_div]
    simp only [comp_apply,e,Real.log_inv,Pi.neg_apply]
  unfold prodEnt
  rw [cond_mass v p i,sub_sub_sub_cancel_right]
  erw [k]
  change av (gibbs (U+Y)) (revS Y*(Real.log ∘ revS Y)) -
    av (gibbs (U+Y)) (revS Y*(Real.log ∘ G)) = _
  rw [reverseAv u y,reverseAv u y,m]
  have z : av (gibbs U) (Real.log ∘ revS Y) = -av (gibbs U) Y := by simp [av,revS,integral_neg]
  rw [z]
  simp only [av,Pi.neg_apply,integral_neg]
  ring

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {Y : configuration d N → ℝ}
variable {h : Fin N → configuration d N → ambientSpace d} {b : ℝ} {w : Fin N → ambientSpace d}

lemma fieldAv (a : fields U h) (i : Fin N) (x : configuration d N) (f : configuration d N → ℝ) :
    conditional U f i x =
    (∫ s : unitSphere d, Real.exp ⟪h i x,s.val⟫ * f (update x i s) ∂sigma d) /
      ∫ s : unitSphere d, Real.exp ⟪h i x,s.val⟫ ∂sigma d := by
  let c := U x-⟪h i x,(x i).val⟫
  have e (s : unitSphere d) : Real.exp (U (update x i s)) = Real.exp c * Real.exp ⟪h i x,s.val⟫ := by
    have j := a i x s
    rw [inner_sub_right] at j
    rw [← Real.exp_add]
    unfold c
    congr 1
    linarith
  unfold conditional
  simp_rw [e,mul_assoc]
  rw [integral_const_mul,integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos c).ne']

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma signTaylor (hd : 0 < d) (a b : ambientSpace d) :
    logMass (a+b) 0-logMass a 0 ≤ ⟪b,mean a 0⟫+‖b‖^2/(2*(d+1)) := by
  let c := ‖b‖^2/(2*(d+1))
  let F := fun t : ℝ => logMass (a+t • b) 0-t*⟪b,mean a 0⟫-t*t*c
  have j (t : ℝ) : HasDerivAt F (⟪b,mean (a+t • b) 0⟫-⟪b,mean a 0⟫-(t+t)*c) t := by
    simpa [F] using ((log_mean a b (g:=0) continuous_const t).sub
      ((hasDerivAt_id' t).mul_const ⟪b,mean a 0⟫)).sub
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const c)
  obtain ⟨t,h,e⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one
    (fun s _ => (j s).continuousAt.continuousWithinAt) (fun s _ => j s)
  let G := fun x : unitSphere d => ⟪t • b,x.val⟫
  have l (x y : unitSphere d) : |G x-G y| ≤ ‖t • b‖*dist x y := by
    unfold G
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Subtype.dist_eq,dist_eq_norm])
  have w := (tilt hd G _ (norm_nonneg _) l a a).1
  have m : mean a G = mean (a+t • b) 0 := by simp [mean,G,inner_add_left]
  rw [m,norm_smul,Real.norm_eq_abs,abs_of_pos h.1] at w
  have z := (abs_real_inner_le_norm b _).trans (mul_le_mul_of_nonneg_left w (norm_nonneg _))
  rw [inner_sub_right] at z
  have r : ‖b‖*(t*‖b‖/(d+1)) = (t+t)*c := by unfold c; field_simp; ring
  simp only [F,one_smul,zero_smul,add_zero,zero_mul,sub_zero,one_mul,div_one] at e
  change _ ≤ _+c
  linarith [(le_abs_self _).trans z]

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {Y : configuration d N → ℝ}
variable {h : Fin N → configuration d N → ambientSpace d} {b : ℝ} {w : Fin N → ambientSpace d}

def extS (Y : configuration d N → ℝ) (w : Fin N → ambientSpace d) := fields Y (fun i _ => w i)
lemma systemAdd (s : system U b) (e : extS Y w) : system (U+Y) b := by
  obtain ⟨h,a,c⟩ := s
  refine ⟨fun i x => h i x+w i,?_,?_⟩
  · intro i x t
    rw [Pi.add_apply,Pi.add_apply,inner_add_left,← a,← e i x t]
    ring
  simpa only [add_sub_add_right_eq_sub] using c

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {Y : configuration d N → ℝ} {h : Fin N → configuration d N → ambientSpace d} {b : ℝ} {w : Fin N → ambientSpace d}

lemma signSite (hd : 0 < d) (a : fields U h) (e : extS Y w)
    (i : Fin N) (x : configuration d N) :
    Real.log (conditional U (Real.exp ∘ Y) i x)-conditional U Y i x ≤
      ‖w i‖^2/(2*(d+1)) := by
  let c := Y x-⟪w i,(x i).val⟫
  let Z := fun (v : ambientSpace d) (s : unitSphere d) => Real.exp ⟪v,s.val⟫
  have C (v) : Continuous (Z v) := by unfold Z; fun_prop
  have p (v) : 0 < ∫ s, Z v s ∂sigma d :=
    integral_pos_of_integrable_nonneg_nonzero (C v) (cont_int (C v))
      (fun _ => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  let A := h i x
  have y (s : unitSphere d) : Y (update x i s) = ⟪w i,s.val⟫+c := by
    have j := e i x s
    rw [inner_sub_right] at j
    unfold c; linarith
  have z (s : unitSphere d) : Z A s * (Real.exp ∘ Y) (update x i s) =
      Real.exp c * Z (A+w i) s := by
    simp only [Z,comp_apply,y,inner_add_left,← Real.exp_add]
    congr 1; ring
  rw [fieldAv a,fieldAv a]
  change Real.log ((∫ s, Z A s * (Real.exp ∘ Y) (update x i s) ∂sigma d) / _) -
    (∫ s, Z A s * Y (update x i s) ∂sigma d) / (∫ s, Z A s ∂sigma d) ≤ _
  simp_rw [z,y,mul_add]
  have v : Continuous (fun s : unitSphere d => ⟪w i,s.val⟫) := by fun_prop
  erw [integral_const_mul,Real.log_div (mul_pos (Real.exp_pos c) (p _)).ne' (p A).ne',
    Real.log_mul (Real.exp_pos _).ne' (p _).ne',Real.log_exp,
    integral_add (cont_int ((C A).mul v)) (cont_int ((C A).mul continuous_const)),integral_mul_const,
    add_div,mul_div_cancel_left₀ _ (p A).ne']
  have j := signTaylor hd A (w i)
  simp only [logMass,mean,Pi.zero_apply,add_zero,real_inner_smul_right] at j
  erw [inner_r (Z A) (C A)] at j
  simp only [Z,div_eq_inv_mul,mul_add] at j ⊢
  linarith

lemma signAverage (hd : 0 < d) (a : fields U h) (e : extS Y w) (i : Fin N) :
    av (gibbs U) (Real.log ∘ conditional U (Real.exp ∘ Y) i)-av (gibbs U) Y ≤
      ‖w i‖^2/(2*(d+1)) := by
  have y := field_continuous e
  have u := field_continuous a
  letI := gibbs_prob u
  have p := cond_good u (f:=Real.exp ∘ Y) ⟨y.rexp,fun _ => Real.exp_pos _⟩ i
  have m : Continuous (Real.log ∘ conditional U (Real.exp ∘ Y) i) :=
    p.1.log fun x => (p.2 x).ne'
  have k {v : configuration d N → ℝ} (j : Continuous v) : Integrable v (gibbs U) :=
    j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z := integral_mono ((k m).sub (k (cond_c u y i))) (integrable_const _) (signSite hd a e i)
  erw [integral_sub (k m) (k (cond_c u y i)),cond_int u y] at z
  simpa [av] using z

def vectorS (w : Fin N → ambientSpace d) (x : configuration d N) := ∑ i, ⟪w i,(x i).val⟫
lemma vectorExt (w : Fin N → ambientSpace d) : extS (vectorS w) w := by
  intro i x s
  unfold vectorS
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [inner_sub_right]
  · intro j _ e; simp [e]
  · simp

lemma signInitial (hd : 0 < d) (s : system U b) (e : extS Y w)
    (l : ∃ L, LipschitzWith L (revS Y)) :
    ((d:ℝ)+1-b)*center (gibbs U) Y ≤ (∑ i, ‖w i‖^2)/2 := by
  have z := factorization hd (U+Y) (systemAdd s e) (revS Y) (fun _ => Real.exp_pos _) l
  obtain ⟨h,a,_⟩ := s
  have j : fields U h := a
  have u := field_continuous j
  have y := field_continuous e
  letI := gibbs_prob u
  have p : 0 < av (gibbs U) (Real.exp ∘ Y) := spin_mass_pos ⟨y.rexp,fun _ => Real.exp_pos _⟩
  simp_rw [reverseDrop u y,reverseEnt u y] at z
  rw [← Finset.mul_sum,mul_left_comm] at z
  have m := (mul_le_mul_iff_right₀ (inv_pos.mpr p)).mp z
  have r := m.trans (Finset.sum_le_sum fun i _ => signAverage hd j e i)
  rw [← Finset.sum_div] at r
  have n : (0:ℝ) < d+1 := by positivity
  field_simp at r
  linarith

lemma vectorLog (hd : 0 < d) (s : system U b) (w : Fin N → ambientSpace d) :
    ((d:ℝ)+1-b)*center (gibbs U) (vectorS w) ≤ (∑ i, ‖w i‖^2)/2 := by
  apply signInitial hd s (vectorExt w)
  let F := fun x : Fin N → ambientSpace d => Real.exp (-(∑ i, ⟪w i,x i⟫)/2)
  have c : ContDiff ℝ ∞ F := by
    have j (i : Fin N) : ContDiff ℝ ∞ (fun x : Fin N → ambientSpace d => ⟪w i,x i⟫) :=
      contDiff_const.inner ℝ (by fun_prop)
    exact ((ContDiff.sum fun i _ => j i).neg.div_const _).exp
  have a : revS (vectorS w) = sqX F := by
    funext x
    simp only [revS,vectorS,sqX,F,embedX,sq,← Real.exp_add,add_halves]
  rw [a]
  exact sq_lip c

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma closedStart {K : Set (Law d N)} {a : ℝ} (l : ∀ i, Continuous (L i))
    (p : good f) (c : Continuous g) (b : ∀ Q ∈ K, ∀ w, defect Q L a w ≤ 0)
    (e : ∀ Q ∈ K, a*prodEnt Q f ≤ av Q g) :
    (∀ Q ∈ closure K, ∀ w, defect Q L a w ≤ 0) ∧
    (∀ Q ∈ closure K, a*prodEnt Q f ≤ av Q g) := by
  constructor
  · intro Q j w
    have h : Continuous (fun R : Law d N => defect R L a w) :=
      (defectC l).comp (continuous_id.prodMk (continuous_const (y:=(a,w))))
    exact closure_minimal (s:=K) (fun R r => b R r w)
      (isClosed_le h continuous_const) j
  · intro Q j
    have h : Continuous (fun R : Law d N => scoreS a (fun T => prodEnt T f) g R) :=
      (scoreC p c).comp (continuous_id.prodMk continuous_const)
    exact sub_nonpos.mp (closure_minimal (s:=K) (fun R r => sub_nonpos.mpr (e R r))
      (isClosed_le h continuous_const) j)

structure FrameS (L : I → configuration d N → ℝ) (W : ℝ) : Prop where
  sites : ∀ i, ∃ w, L i = vectorS w
  combo : ∀ v, ∃ w, linS L v = vectorS w ∧ (∑ i, ‖w i‖^2) ≤ W*∑ i, (v i)^2
lemma frameStart {W b : ℝ} (hd : 0 < d) (r : FrameS L W) (o : 0 < W)
    (s : system U b) (P : Law d N) (p : (P : Measure (configuration d N)) = gibbs U) (v : I → ℝ) :
    defect P L (((d:ℝ)+1-b)/W) v ≤ 0 := by
  obtain ⟨w,e,j⟩ := r.combo v
  unfold defect penS
  rw [e,p]
  have z := vectorLog hd s w
  field_simp
  linarith

end

end TiltedSphere.Spin
