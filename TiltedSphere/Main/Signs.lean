import TiltedSphere.Analysis.LinearStatistics

/-! Apply the quadratic tilt bound to a symmetric matrix after subtracting its lowest eigenvalue. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Function Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d N : ℕ}

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {B : couplingMatrix N}

lemma signDot {n : ℕ} (x y : siteVector n) : ⟪x,y⟫ = ∑ i, x i*y i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

def spinColumn (x : configuration d N) (k : Fin (d+1)) : siteVector N :=
  WithLp.toLp 2 fun i => (x i).val k
lemma sumColumns (x : configuration d N) : (∑ k, ‖spinColumn x k‖^2) = N := by
  simp only [← real_inner_self_eq_norm_sq,signDot,spinColumn]
  rw [Finset.sum_comm]
  have e (i) : (∑ k, (x i).val k*(x i).val k) = 1 := by
    rw [← signDot,real_inner_self_eq_norm_sq,norm_val_eq_one,one_pow]
  simp [e]

lemma signGram (B : couplingMatrix N) (x : configuration d N) :
    (∑ k, ⟪spinColumn x k,B.toEuclideanLin (spinColumn x k)⟫) =
      ∑ i, ∑ j, B i j*⟪(x i).val,(x j).val⟫ := by
  simp only [signDot,Matrix.toEuclideanLin_apply,
    Matrix.mulVec,dotProduct,spinColumn,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

lemma signDiagonal (B : couplingMatrix N) (x : configuration d N) :
    (∑ i, ∑ j, B i j*⟪(x i).val,(x j).val⟫) =
      2*pairTerm B x + ∑ i, B i i := by
  unfold pairTerm
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : B i i = ∑ j, if i=j then B i j else 0 := by simp
  conv => rhs; rhs; rw [e]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i=j
  · subst j; simp
  simp [a]

def rayS (B : couplingMatrix N) := Set.range fun v : Metric.sphere (0 : siteVector N) 1 =>
  ⟪v.val,B.toEuclideanLin v.val⟫
lemma rayBounds (h : B.IsHermitian) :
    0 ≤ width B ∧ ∀ i, sInf (rayS B) ≤ h.eigenvalues i ∧
      h.eigenvalues i-sInf (rayS B) ≤ width B := by
  have c : IsCompact (rayS B) := isCompact_range
    (continuous_subtype_val.inner (𝕜:=ℝ) (B.toEuclideanLin.continuous_of_finiteDimensional.comp
      continuous_subtype_val))
  change 0 ≤ sSup (rayS B)-sInf (rayS B) ∧ ∀ i, _ ∧ _ ≤ sSup (rayS B)-sInf (rayS B)
  constructor
  · rcases (rayS B).eq_empty_or_nonempty with e|e
    · simp [e,Real.sSup_empty,Real.sInf_empty]
    exact sub_nonneg.mpr (csInf_le_csSup c.bddBelow c.bddAbove e)
  intro i
  have p := h.eigenvectorBasis.orthonormal.1 i
  have e : h.eigenvalues i ∈ rayS B := by
    refine ⟨⟨h.eigenvectorBasis i,by simp [p]⟩,?_⟩
    have z : B.toEuclideanLin (h.eigenvectorBasis i) =
        h.eigenvalues i • h.eigenvectorBasis i := by
      rw [Matrix.toEuclideanLin_apply,h.mulVec_eigenvectorBasis]
      rfl
    change ⟪h.eigenvectorBasis i,B.toEuclideanLin (h.eigenvectorBasis i)⟫ = _
    rw [z,real_inner_smul_right,real_inner_self_eq_norm_sq,p]
    ring
  exact ⟨csInf_le c.bddBelow e,sub_le_sub (le_csSup c.bddAbove e) le_rfl⟩

def rootS (h : B.IsHermitian) (i : Fin N) :=
  Real.sqrt (h.eigenvalues i-sInf (rayS B))
lemma signSpectral (h : B.IsHermitian) (v : siteVector N) :
    (∑ i, (rootS h i*h.eigenvectorBasis.repr v i)^2) =
      ⟪v,B.toEuclideanLin v⟫-sInf (rayS B)*‖v‖^2 := by
  let e := h.eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner v v,
    ← e.sum_inner_mul_inner v (B.toEuclideanLin v),Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z : B.toEuclideanLin (e i) = h.eigenvalues i • e i := by
    unfold e
    rw [Matrix.toEuclideanLin_apply,h.mulVec_eigenvectorBasis]
    rfl
  have q := (Matrix.isHermitian_iff_isSymmetric.mp h) (e i) v
  rw [← q,z,real_inner_smul_left,real_inner_comm (e i) v]
  unfold rootS e
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ((rayBounds h).2 i).1),
    OrthonormalBasis.repr_apply_apply]
  ring

def synthS (h : B.IsHermitian) (v : Fin N → ℝ) :=
  h.eigenvectorBasis.repr.symm (WithLp.toLp 2 fun i => rootS h i*v i)
lemma signSynth (h : B.IsHermitian) (v : Fin N → ℝ) :
    (∀ x : siteVector N, ⟪synthS h v,x⟫ =
      ∑ i, v i*(rootS h i*h.eigenvectorBasis.repr x i)) ∧
    ‖synthS h v‖^2 ≤ width B*∑ i, (v i)^2 := by
  constructor
  · intro x
    rw [← h.eigenvectorBasis.repr.inner_map_map,synthS,
      LinearIsometryEquiv.apply_symm_apply,signDot]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    ring
  rw [synthS,LinearIsometryEquiv.norm_map,← real_inner_self_eq_norm_sq,signDot,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [← sq,mul_pow,rootS,
    Real.sq_sqrt (sub_nonneg.mpr ((rayBounds h).2 i).1)]
  exact mul_le_mul_of_nonneg_right ((rayBounds h).2 i).2 (sq_nonneg _)

def featuresS (d : ℕ) (h : B.IsHermitian) (j : Fin (d+1) × Fin N) (x : configuration d N) :=
  rootS h j.2 * h.eigenvectorBasis.repr (spinColumn x j.1) j.2
lemma signCombo (h : B.IsHermitian) (v : Fin (d+1) × Fin N → ℝ) :
    ∃ w, linS (featuresS d h) v = vectorS w ∧
      (∑ i, ‖w i‖^2) ≤ width B*∑ i, (v i)^2 := by
  let V := fun k i => v (k,i)
  let w : Fin N → ambientSpace d := fun j => WithLp.toLp 2 fun k => synthS h (V k) j
  refine ⟨w,?_,?_⟩
  · funext x
    unfold linS vectorS
    rw [Fintype.sum_prod_type]
    simp only [signDot,w]
    conv => rhs; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := (signSynth h (V k)).1 (spinColumn x k)
    rw [signDot] at e
    exact e.symm
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp only [← real_inner_self_eq_norm_sq,signDot,w]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have e := (signSynth h (V k)).2
  rw [← real_inner_self_eq_norm_sq,signDot] at e
  exact e

lemma matrixFrame (d : ℕ) (h : B.IsHermitian) {W : ℝ} (p : width B ≤ W) :
    FrameS (featuresS d h) W := by
  constructor
  · intro j
    obtain ⟨w,e,_⟩ := signCombo h (d:=d) (fun i => if j=i then 1 else 0)
    refine ⟨w,?_⟩
    rw [← e]
    funext x
    simp [linS,ite_mul]
  · intro v
    obtain ⟨w,e,l⟩ := signCombo h v
    exact ⟨w,e,l.trans (mul_le_mul_of_nonneg_right p (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}

lemma gibbsPath (u : Continuous U) (y : Continuous Y) (r : ℝ)
    (e : (P : Measure (configuration d N)) = gibbs U) :
    (pathS P y r : Measure (configuration d N)) = gibbs (U+fun x => r*Y x) := by
  let B : Law d N := ⟨base d N,baseProb d N⟩
  have wq : P = shiftSign B u := by
    apply Subtype.ext
    exact e
  rw [wq]
  unfold pathS
  rw [shiftAdd]
  rfl

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma gibbsConst (U Y : configuration d N → ℝ) (r : ℝ) (h : ∀ x, U x = Y x+r) :
    gibbs U = gibbs Y := by
  simp only [gibbs,h,Real.exp_add,integral_mul_const,mul_div_mul_right _ _ (Real.exp_pos r).ne']

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {B : couplingMatrix N}

lemma matrixLaw (h : B.IsHermitian) (U : configuration d N → ℝ) :
    gibbs (U+fun x => 1/2*sqSum (featuresS d h) x) = gibbs (U+pairTerm B) := by
  apply gibbsConst _ _ (((∑ i, B i i)-sInf (rayS B)*N)/2)
  intro x
  simp only [Pi.add_apply,sqSum,Fintype.sum_prod_type,featuresS]
  simp_rw [signSpectral]
  rw [Finset.sum_sub_distrib,signGram,signDiagonal,← Finset.mul_sum,sumColumns]
  ring

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma signCoeff (hd : 0 < d) {b W : ℝ} (p : 0 < W) (h : b+W < (d:ℝ)+1) :
    ∃ k : ℝ, 0 < k ∧ k*(((d:ℝ)+1-b)/W) = bound d b ∧
      k*(((d:ℝ)+1-b)/W-1) = bound d (b+W) := by
  have n : (0:ℝ) < d+1 := by positivity
  have v : 0 ≤ 1-b/(d+1) := sub_nonneg.mpr ((div_le_iff₀ n).mpr (by linarith))
  have w : 0 ≤ 1-(b+W)/(d+1) := sub_nonneg.mpr ((div_le_iff₀ n).mpr (by linarith))
  refine ⟨d*W/(d+1),by positivity,?_⟩
  unfold bound
  rw [max_eq_left v,max_eq_left w]
  constructor <;> field_simp; ring

end

section
variable {F G : ℝ → ℝ} {a b c u v w : ℝ}

lemma signLogSum {x m t : ℝ} (p : 0 ≤ x) (q : 0 < m) (h : 0 < t) :
    (x+t)*Real.log (x+t)-(x+t)*Real.log (m+t) ≤ x*Real.log x-x*Real.log m := by
  let r := (x+t)/(m+t)
  have a : 0 < x+t := by positivity
  have b : 0 < m+t := by positivity
  have z : 0 < r := div_pos a b
  have l := Real.log_le_sub_one_of_pos z
  have e : (m+t)*r = x+t := mul_div_cancel₀ _ b.ne'
  have k : x*Real.log m+x*Real.log r-x*Real.log x ≤ m*r-x := by
    rcases p.eq_or_lt with w|w
    · rw [← w]; simpa using (mul_pos q z).le
    have j := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos q z) w)) w.le
    rw [Real.log_div (mul_pos q z).ne' w.ne',Real.log_mul q.ne' z.ne',sub_mul,sub_mul,
      div_mul_cancel₀ _ w.ne'] at j
    linarith
  have d : Real.log r = Real.log (x+t)-Real.log (m+t) := Real.log_div a.ne' b.ne'
  linarith [mul_le_mul_of_nonneg_left l h.le,congrArg (fun y => (x+t)*y) d]

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {Y : configuration d N → ℝ} {h : Fin N → configuration d N → ambientSpace d} {b : ℝ} {w : Fin N → ambientSpace d}

lemma entTranslate [IsProbabilityMeasure μ] (c : Continuous f) (p : ∀ x, 0 ≤ f x)
    {t : ℝ} (h : 0 < t) : prodEnt μ (fun x => f x+t) ≤ prodEnt μ f := by
  let m := av μ f
  have i {v : configuration d N → ℝ} (j : Continuous v) : Integrable v μ :=
    j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : 0 ≤ m := integral_nonneg p
  rcases a.eq_or_lt with e|e
  · have z := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ p) (i c)).mp e.symm
    have r : (∫ x, (f x+t)*Real.log (f x+t) ∂μ) = ∫ _ : configuration d N, t*Real.log t ∂μ := by
      apply integral_congr_ae; filter_upwards [z] with x hx; simp [show f x = 0 from hx]
    have s : (∫ x, f x*Real.log (f x) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae; filter_upwards [z] with x hx; simp [show f x = 0 from hx]
    unfold prodEnt
    change 0 = ∫ x, f x ∂μ at e
    simp [r,s,integral_add (i c) (integrable_const t),← e]
  have w := c.add (continuous_const (y:=t))
  have b := i (Real.continuous_mul_log.comp w)
  have d := i (Real.continuous_mul_log.comp c)
  have l := integral_mono (b.sub ((i w).mul_const (Real.log (m+t))))
    (d.sub ((i c).mul_const (Real.log m))) (fun x => signLogSum (p x) e h)
  erw [integral_sub b ((i w).mul_const _),integral_sub d ((i c).mul_const _),
    integral_mul_const,integral_mul_const] at l
  simpa [prodEnt,m,av,integral_add (i c) (integrable_const t)] using l

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

lemma quadraticZero {K : Set (Law d N)} {a : ℝ} (l : ∀ i, Continuous (L i))
    (q : Continuous (sqSum L)) (k : stableS (closure K) l) (ha : 1 < a)
    (b : ∀ Q ∈ K, ∀ w, defect Q L a w ≤ 0) (p : P ∈ K)
    (w : Continuous f) (z : ∀ x, 0 ≤ f x) (c : Continuous g)
    (e : ∀ Q ∈ K, a*prodEnt Q f ≤ av Q g) :
    (a-1)*prodEnt (pathS P q (1/2)) f ≤ av (pathS P q (1/2)) g := by
  let R := pathS P q (1/2)
  have m := (continuous_const (y:=a-1)).mul (ent_c (μ:=(R : Measure (configuration d N))) w)
  suffices (a-1)*prodEnt R (fun x => f x+0) ≤ av R g by simpa [R] using this
  apply le_of_tendsto (m.continuousWithinAt (s:=Ioi 0) (x:=0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have j : good (fun x => f x+t) := ⟨w.add continuous_const,fun x => add_pos_of_nonneg_of_pos (z x) ht⟩
  obtain ⟨x,y⟩ := closedStart l j c b (fun Q r =>
    (mul_le_mul_of_nonneg_left (entTranslate w z ht) (by linarith : 0 ≤ a)).trans (e Q r))
  exact quadraticEntropy l q k isClosed_closure.isCompact ha x (subset_closure p) j c y

end

section
variable {F G : ℝ → ℝ} {a b c u v w : ℝ}

lemma fixedInvariant {T : Type} [TopologicalSpace T] {K : Set T}
    (F : T → ℝ → T) (c : Continuous (fun z : T × ℝ => F z.1 z.2))
    (h : ∀ x ∈ K, ∀ t, F x t ∈ K) (x : T) (p : x ∈ closure K) (t : ℝ) :
    F x t ∈ closure K := by
  have m : MapsTo (fun y => F y t) K K := fun y j => h y j t
  exact m.closure (c.comp (continuous_id.prodMk (continuous_const (y:=t)))) p

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {P : Law d N} {Y : configuration d N → ℝ}
variable {H : Law d N → ℝ} {J D : (configuration d N → ℝ) → ℝ} {A ε : ℝ}
variable {I : Type} [Fintype I] {L : I → configuration d N → ℝ}

omit [Fintype I] in
lemma stableClosure {K : Set (Law d N)} (l : ∀ i, Continuous (L i))
    (h : stableS K l) : stableS (closure K) l := by
  exact fun P p i r => fixedInvariant (K:=K) (fun Q => pathS Q (l i))
    (pathCSign (l i)) (fun Q z => h Q z i) P p r

def familyS (d N : ℕ) (b : ℝ) : Set (Law d N) :=
  {P | ∃ U : configuration d N → ℝ, system U b ∧ (P : Measure (configuration d N)) = gibbs U}
set_option maxHeartbeats 300000 in
omit [Fintype I] in
lemma familyStable (b : ℝ) (l : ∀ i, Continuous (L i))
    (h : ∀ i, ∃ w, extS (L i) w) : stableS (closure (familyS d N b)) l := by
  apply stableClosure
  rintro Q ⟨V,s,e⟩ i r
  obtain ⟨w,j⟩ := h i
  have z : extS (fun x => r*L i x) (fun k => r • w k) := by
    intro k x t
    rw [real_inner_smul_left,← mul_sub,j k x t]
  refine ⟨V+(fun x => r*L i x),systemAdd s z,?_⟩
  obtain ⟨m,a,_⟩ := s
  have u := field_continuous (h:=m) (U:=V) a
  exact gibbsPath u (l i) r e

set_option maxHeartbeats 600000 in
lemma frameLSI {W b : ℝ} (hd : 0 < d) (s : system U b) (r : FrameS L W)
    (o : 0 < W) (h : b+W < (d:ℝ)+1) :
    spinLSI (U+fun x => 1/2*sqSum L x) (bound d (b+W)) := by
  intro F c
  obtain ⟨k,p,j,m⟩ := signCoeff hd o h
  let a := ((d:ℝ)+1-b)/W
  have ha : 1 < a := (lt_div_iff₀ o).mpr (by linarith)
  have ex (i) : ∃ w, extS (L i) w := by
    obtain ⟨w,e⟩ := r.sites i
    exact ⟨w,e.symm ▸ vectorExt w⟩
  have l (i) : Continuous (L i) := field_continuous (ex i).choose_spec
  have q : Continuous (sqSum L) := by unfold sqSum; fun_prop
  have u : Continuous U := field_continuous s.choose_spec.1
  let P : Law d N := ⟨gibbs U,gibbs_prob u⟩
  let g := fun x => (2/k)*∑ i, siteEnergy F i x
  have v : Continuous g := continuous_const.mul (continuous_finset_sum _ (fun i _ => energy_c c i))
  have e : ∀ Q ∈ familyS d N b, a*prodEnt Q (sqX F) ≤ av Q g := by
    rintro Q ⟨V,y,z⟩
    rw [z]
    unfold av g
    rw [integral_const_mul,div_mul_eq_mul_div 2 k,le_div_iff₀ p,mul_comm _ k,← mul_assoc,j]
    exact spins_lower hd b N V y F c
  have w := quadraticZero l q (familyStable b l ex) ha
    (fun Q z t => frameStart hd r o z.choose_spec.1 Q z.choose_spec.2 t)
    (P:=P) ⟨U,s,rfl⟩ (sq_lip c).choose_spec.continuous (fun x => sq_nonneg _) v e
  rw [gibbsPath u q _ (P:=P) rfl] at w
  unfold av g at w
  rw [integral_const_mul,div_mul_eq_mul_div 2 k,le_div_iff₀ p,mul_comm _ k,← mul_assoc,m] at w
  exact w

end

section
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
variable {B : couplingMatrix N}

theorem signs {b : ℝ} (hd : 0 < d) (U : configuration d N → ℝ) (s : system U b)
    (B : couplingMatrix N) (hs : B.IsSymm) (hw : b + width B < (d:ℝ)+1) :
    spinLSI (U + pairTerm B) (bound d (b + width B)) := by
  have h : B.IsHermitian := by
    change B.conjTranspose = B
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg (fun M : couplingMatrix N => M i j) hs
  intro F c
  have v : Continuous (fun t => bound d (b+t)*prodEnt (gibbs (U+pairTerm B)) (sqX F)) := by
    unfold bound
    fun_prop
  apply le_of_tendsto (v.continuousWithinAt (s:=Ioi (width B)) (x:=width B))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show width B < (d:ℝ)+1-b by linarith))] with W p q
  change width B < W at p
  change W < (d:ℝ)+1-b at q
  have a := frameLSI hd s (matrixFrame d h p.le) ((rayBounds h).1.trans_lt p) (by linarith)
  unfold spinLSI at a
  rw [matrixLaw h] at a
  exact a F c

end

end TiltedSphere.Spin
