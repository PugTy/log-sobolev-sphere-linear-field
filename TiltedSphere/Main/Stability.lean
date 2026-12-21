import TiltedSphere.Analysis.LocalStability
import TiltedSphere.Analysis.Minimizers

/-! Use compactness to extend the local estimate to the full unit sphere in the function space. Test transverse perturbations to show optimality of the power. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.StabilityProof
open Gap
variable {d : ℕ} {u : SobolevPair d} {b k : ℝ}

lemma compact (hd : 0 < d) (hk : 0 ≤ k) (v : ℕ → SobolevPair d)
    (m : ∀ i, v i ∈ admissible d)
    (t : Tendsto (fun i => functional k (v i)) atTop (𝓝 (minimumValue d k))) :
    ∃ (s : ℕ → ℕ) (u : SobolevPair d) (q : ℝ), StrictMono s ∧ isMinimizer k u ∧
      2 < q ∧ (d:ℝ)*(q-2) < 2*q ∧
      Tendsto (fun i => ∫ x, |(v (s i)).1 x-u.1 x|^q ∂sigma d) atTop (𝓝 0) ∧
      Tendsto (fun i => dirichletEnergy (v (s i)).2) atTop (𝓝 (dirichletEnergy u.2)) := by
  obtain ⟨q,a,b,p,l,pa,L,C⟩ := perturbation_estimates hd k
  obtain ⟨B,hB⟩ := t.bddAbove_range
  have j (i : ℕ) : v i ∈ admissible d ∧ dirichletEnergy (v i).2 ≤ (B+b)/a :=
    ⟨m i,(le_div_iff₀ pa).mpr (by linarith [L _ (m i),show functional k (v i) ≤ B from hB ⟨i,rfl⟩])⟩
  obtain ⟨w,hw,s,hs,T,e⟩ := rellich_compactness hd q p l v _ j
  have c := C (fun i => v (s i)) w _ (fun i => j _) hw.1 T
  have g : Tendsto (fun i => dirichletEnergy (v (s i)).2) atTop (𝓝 (minimumValue d k-perturbation k w.1)) := by
    simpa [Function.comp_def,functional] using (t.comp hs.tendsto_atTop).sub c
  have b1 := minimum_value_le hd hk hw
  unfold functional at b1
  have eq : dirichletEnergy w.2 = minimumValue d k-perturbation k w.1 := by linarith [e _ g]
  refine ⟨s,w,q,hs,⟨hw,fun y hy => ?_⟩,p,l,T,eq.symm ▸ g⟩
  exact le_trans (by unfold functional; rw [eq]; exact le_of_eq (by ring)) (minimum_value_le hd hk hy)

lemma mass_diff (m : u ∈ admissible d) {v : SobolevPair d} (n : v ∈ admissible d) :
    mass (diff u v).1 = 2-2*(∫ x, u.1 x*v.1 x ∂sigma d) := by
  have i : Integrable (fun x => u.1 x*v.1 x) (sigma d) := m.1.1.integrable_mul n.1.1
  have e : (2:ℝ) = (∫ x, u.1 x^2 ∂sigma d)+(∫ x, v.1 x^2 ∂sigma d) := by rw [m.2,n.2]; norm_num
  conv => rhs; lhs; rw [e]
  rw [← integral_add m.1.1.integrable_sq n.1.1.integrable_sq,← integral_const_mul,
    ← integral_sub (show Integrable (fun x => u.1 x^2+v.1 x^2) (sigma d) from
      m.1.1.integrable_sq.add n.1.1.integrable_sq) (i.const_mul _)]
  unfold mass
  apply integral_congr_ae
  filter_upwards with x
  simp only [diff]; ring

lemma pot_limit {q : ℝ} (p : 2 < q) (k : ℝ) {v : ℕ → unitSphere d → ℝ} {f : unitSphere d → ℝ}
    (hu : ∀ i, MemLp (v i) (ENNReal.ofReal q) (sigma d)) (h : MemLp f (ENNReal.ofReal q) (sigma d))
    (t : Tendsto (fun i => ∫ x, |v i x - f x| ^ q ∂sigma d) atTop (𝓝 0)) :
    Tendsto (fun i => gapPotential k (v i)) atTop (𝓝 (gapPotential k f)) := by
  have j : Tendsto (fun i => exponentialMoment k (v i) 0) atTop (𝓝 (exponentialMoment k f 0)) := by
    simpa only [exponentialMoment,mul_comm (w _ _ _)] using (scalar_tests p hu h t).2 _ (wc k 0)
  simpa [extra] using (extra_limit p k hu h t).sub ((j.pow 2).const_mul (Gap.penaltyScale d k))

lemma strong (hd : 0 < d) {q : ℝ} (p : 2 < q) (l : (d:ℝ)*(q-2)<2*q)
    (v : ℕ → SobolevPair d) (m : ∀ i, v i ∈ admissible d) (n : line d b k ∈ admissible d)
    (t : Tendsto (fun i => ∫ x, |(v i).1 x-(line d b k).1 x|^q ∂sigma d) atTop (𝓝 0))
    (e : Tendsto (fun i => dirichletEnergy (v i).2) atTop (𝓝 (dirichletEnergy (line d b k).2))) :
    Tendsto (fun i => size (diff (v i) (line d b k))) atTop (𝓝 0) := by
  let a := line d b k
  have mem := (moment_of_scalar p (scalar_of_tail p (zonal_tail hd q p l))).1
  have j := fun i => mem _ _ (m i).1
  have h := mem _ _ n.1
  have c : Continuous a.1 := (cont_diff_wave _ _).continuous.comp continuous_subtype_val
  have x := (scalar_tests p j h t).2 _ c
  have g : (∫ y, a.1 y*a.1 y ∂sigma d) = 1 := by simp_rw [← sq]; exact n.2
  have w : Tendsto (fun i => mass (diff (v i) a).1) atTop (𝓝 0) := by
    unfold a
    simp_rw [fun i => mass_diff (m i) n]
    simpa [a] using (show Tendsto (fun i => 2-2*(∫ y, (v i).1 y*a.1 y ∂sigma d))
      atTop (𝓝 (2-2*1)) by rw [← g]; exact (x.const_mul 2).const_sub 2)
  have f : Tendsto (fun i => form k (v i)) atTop (𝓝 0) := by
    rw [← form_line d b k]
    exact e.add (pot_limit p k j h t)
  obtain ⟨B,_,L⟩ := en_bound k d
  refine squeeze_zero (fun i => (size_bounds _).1.trans (size_bounds _).2) (fun i => ?_)
    (show Tendsto (fun i => form k (v i)+B*mass (diff (v i) a).1) atTop (𝓝 0)
      by simpa using f.add (w.const_mul B))
  have b1 := L _ (difference_weak (m i).1 n.1)
  rw [form_diff (m i).1] at b1
  exact b1

theorem limit_line (hd : 0 < d) (hk : 0 ≤ k) (v : ℕ → SobolevPair d)
    (m : ∀ i, v i ∈ admissible d)
    (t : Tendsto (fun i => functional k (v i)) atTop (𝓝 (minimumValue d k))) :
    ∃ (s : ℕ → ℕ) (b r : ℝ), StrictMono s ∧ (r=k ∨ r= -k) ∧ line d b r ∈ admissible d ∧
      Tendsto (fun i => size (diff (v (s i)) (line d b r))) atTop (𝓝 0) := by
  obtain ⟨u,w,q,hu,hw,p,l,tq,te⟩ := compact hd hk v m t
  obtain ⟨b,r,o,h⟩ := classify_minimizer hd hk hw
  have a : w.1 =ᵐ[sigma d] (line d b r).1 := by
    filter_upwards [h] with x hx
    rw [hx]
    simp only [line,restrictToSphere,exponentialMode,height]
    ring_nf
  have g := isWeakGradient.unique hw.1.1 (line_weak d b r) a
  have n : line d b r ∈ admissible d := by
    refine ⟨line_weak _ _ _,Eq.trans (integral_congr_ae ?_) hw.1.2⟩
    filter_upwards [a] with x hx
    rw [hx]
  refine ⟨u,b,r,hu,o,n,strong hd p l (fun i => v (u i)) (fun _ => m _) n ?_ ?_⟩
  · apply tq.congr
    intro i
    exact integral_congr_ae (by filter_upwards [a] with x hx; rw [hx])
  have j : dirichletEnergy w.2 = dirichletEnergy (line d b r).2 :=
    integral_congr_ae (by filter_upwards [g] with x hx; rw [hx])
  rw [← j]; exact te
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology

namespace Spectral.StabilityProof
open Gap
variable {d : ℕ} {u : SobolevPair d} {b k : ℝ}

def distanceLoss (k : ℝ) (u : SobolevPair d) (D : ℝ) :=
  D ≤ 1 ∧ ∀ b r : ℝ, (r=k ∨ r= -k) → D ≤ mass (diff u (line d b r)).1

theorem uniform (hd : 0 < d) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ admissible d, ∀ D, distanceLoss k v D → c*D ≤ functional k v-minimumValue d k := by
  by_contra! h
  let a := fun i : ℕ => 1/((i:ℝ)+1)
  have p (i) : 0 < a i := by unfold a; positivity
  have t : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v m D L j using fun i => h _ (p i)
  have l (i) := minimum_value_le hd hk.le (m i)
  have dp (i) : 0 < D i := pos_of_mul_pos_right ((sub_nonneg.mpr (l i)).trans_lt (j i)) (p i).le
  have g : Tendsto (fun i => functional k (v i)) atTop (𝓝 (minimumValue d k)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i => a i + minimumValue d k) atTop (𝓝 (minimumValue d k)) by
        simpa only [zero_add] using t.add_const (minimumValue d k)) l ?_
    intro i
    linarith [j i,mul_le_of_le_one_right (p i).le (L i).1]
  obtain ⟨s,b,r,hs,o,n,T⟩ := limit_line hd hk.le v m g
  have height : r ≠ 0 := by rcases o with e|e <;> linarith
  obtain ⟨c,cp,δ,e,R⟩ := coercive hd height n
  obtain ⟨i,hi,lt⟩ := ((T.eventually (gt_mem_nhds e)).and
    ((t.comp hs.tendsto_atTop).eventually (gt_mem_nhds cp))).exists
  have y := (L (s i)).2 b r o
  have B := R _ (m (s i)) ((dp _).trans_le y) hi
  have sameCost : functional r (v (s i))-minimumValue d r = functional k (v (s i))-minimumValue d k := by
    rcases o with h|h <;> simp [h,functional,perturbation,minimumValue,flip_height_coordinate]
  rw [sameCost] at B
  exact (j _).not_ge ((mul_le_mul (show a (s i) ≤ c from lt.le) y (dp _).le cp.le).trans B)

def candidate (k c : ℝ) (b : Bool) (x : unitSphere d) :=
  c*(if b then Real.exp (-k*height x) else 1)

lemma distance_upper (f : unitSphere d → ℝ) (k c : ℝ) (b : Bool) :
    extremalDistance k f^2 ≤ weightedMass k (fun x => f x-candidate k c b x) := by
  let D := fun (i : Bool) (r : ℝ) => Real.sqrt (weightedMass k (fun x => f x-candidate k r i x))
  have p (i : Bool) : 0 ≤ ⨅ r, D i r := le_ciInf (fun r => Real.sqrt_nonneg _)
  have j : 0 ≤ extremalDistance k f := le_ciInf p
  have l : extremalDistance k f ≤ D b c :=
    (ciInf_le (show BddBelow (range fun i => ⨅ r, D i r) from
      ⟨0,forall_mem_range.mpr p⟩) b).trans (ciInf_le
        ⟨0,forall_mem_range.mpr fun _ => Real.sqrt_nonneg _⟩ c)
  exact (pow_le_pow_left₀ j l 2).trans (Real.sq_sqrt
    (show 0 ≤ weightedMass k (fun x => f x-candidate k c b x) from integral_nonneg
      fun _ => sq_nonneg _)).le

lemma mode_candidate (k a b r : ℝ) (o : r=k ∨ r= -k) :
    ∃ i : Bool, (unwind k a (line d b r)).1 = candidate k (a*b) i := by
  rcases o with h|h
  · refine ⟨false,?_⟩
    funext x
    simp only [candidate,unwind,line,restrictToSphere,exponentialMode,h,Bool.false_eq_true,if_false]
    rw [neg_div,neg_mul,Real.exp_neg]
    field_simp
  refine ⟨true,?_⟩
  funext x
  simp only [candidate,unwind,line,restrictToSphere,exponentialMode,h,if_true,height]
  rw [show -k*x.val 0 = -k/2*x.val 0 + -k/2*x.val 0 by ring,Real.exp_add]
  ring

lemma loss_distance {f : unitSphere d → ℝ} (n : weightedMass k f = 1)
    (e : (unwind k b u).1 = f) (j : b^2/partitionFunction d k = 1) :
    distanceLoss k u (extremalDistance k f^2) := by
  constructor
  · simpa [candidate,n] using distance_upper f k 0 false
  intro a r o
  obtain ⟨i,h⟩ := mode_candidate (d:=d) k b a r o
  refine (distance_upper f k (b*a) i).trans (le_of_eq ?_)
  rw [← h,← e]
  have w : (fun x => (unwind k b u).1 x - (unwind k b (line d a r)).1 x) =
      (unwind k b (diff u (line d a r))).1 := by
    funext x
    simp only [unwind,diff,sub_mul]
  rw [w,weightedMass,integral_tilted_law]
  simp_rw [unwind_sq,j,one_mul]
  rfl

theorem stability (hd : 0 < d) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ f G, @isWeakGradient d f G → weightedMass k f = 1 →
      c * extremalDistance k f ^ 2 ≤ 2 * weakGap k d f G := by
  obtain ⟨c,p,h⟩ := uniform hd hk
  refine ⟨4*c,by positivity,fun f G j n => ?_⟩
  obtain ⟨b,bp,v,hv,e,a⟩ := represent k j (by rw [n]; norm_num)
  rw [n] at a
  have l := loss_distance n e a
  have g := gap_congr k (v:=unwind k b v) j (hv.1.times (cont_diff_wave b (-k/2)))
    (ae_of_all _ (congrFun e.symm))
  rw [g,unw_gap hd k b bp.ne' hv,a]
  linarith [h v hv _ l]
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.StabilityProof
variable {d : ℕ} {a : unitSphere d} {k : ℝ}

def ρ (k : ℝ) (x : unitSphere d) := Real.exp (k*height x)/partitionFunction d k
lemma rho_c (k : ℝ) : Continuous (ρ (d:=d) k) := (weight_cont d k).div_const _
lemma rho_p (k : ℝ) (x : unitSphere d) : 0 < ρ k x := div_pos (Real.exp_pos _) (partition_function_pos _ _)
lemma rho_int (d : ℕ) (k : ℝ) : (∫ x, ρ k x ∂sigma d) = 1 := by
  unfold ρ
  rw [integral_div]
  exact div_self (partition_function_pos _ _).ne'

lemma ht_c (a : unitSphere d) : Continuous (axisHeight a) := by unfold axisHeight; fun_prop

lemma ht_pos (a : unitSphere d) (k : ℝ) : 0 < weightedMass k (axisHeight a) := by
  rw [weightedMass,integral_tilted_law]
  have c := (rho_c k).mul ((ht_c a).pow 2)
  exact integral_pos_of_integrable_nonneg_nonzero c (cont_int c)
    (fun x => mul_nonneg (rho_p k x).le (sq_nonneg _)) (x:=a)
    (mul_pos (rho_p k a) (by rw [axis_height_self]; norm_num)).ne'

lemma split_mass (k t : ℝ) (ha : height a = 0) {g : unitSphere d → ℝ} (c : Continuous g)
    (e : ∀ x, g (act (mirror a) x) = g x) :
    weightedMass k (fun x => g x+t*axisHeight a x) =
      weightedMass k g + t^2*weightedMass k (axisHeight a) := by
  let f := fun x => ρ k x*(g x+t*axisHeight a x)^2
  have cf : Continuous f := (rho_c k).mul ((c.add (continuous_const.mul (ht_c a))).pow 2)
  have w (x) : ρ k (act (mirror a) x) = ρ k x := by
    have j := mirror_transverse ((pole_height a).trans ha) x
    rw [pole_height,pole_height] at j
    simp [ρ,j]
  have i := int_act (mirror a) f
  have j : (∫ x, f (act (mirror a) x) ∂sigma d)+(∫ x, f x ∂sigma d) =
      2*((∫ x, ρ k x*g x^2 ∂sigma d)+t^2*(∫ x, ρ k x*axisHeight a x^2 ∂sigma d)) := by
    have m := cont_int ((rho_c k).mul (c.pow 2))
    have n := cont_int ((rho_c k).mul ((ht_c a).pow 2))
    rw [← integral_add (cont_int (show Continuous (fun x => f (act (mirror a) x)) from cf.comp (act_cont _))) (cont_int cf),
      ← integral_const_mul (t^2),← integral_add m (n.const_mul _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f,w,e,mirror_axis]
    ring
  rw [i] at j
  unfold weightedMass
  rw [integral_tilted_law,integral_tilted_law,integral_tilted_law]
  unfold f ρ at j
  linarith

lemma trial_distance (ha : height a = 0) (k m t : ℝ) (p : 0 < t) :
    extremalDistance k (fun x => m+t*axisHeight a x) = t*Real.sqrt (weightedMass k (axisHeight a)) := by
  have n := ht_pos a k
  have q : 0 < t*Real.sqrt (weightedMass k (axisHeight a)) := by positivity
  apply le_antisymm
  · have l := distance_upper (fun x => m+t*axisHeight a x) k m false
    have e : weightedMass k (fun x => t*axisHeight a x) = t^2*weightedMass k (axisHeight a) := by
      simp only [weightedMass,mul_pow,integral_const_mul]
    simp only [candidate,Bool.false_eq_true,if_false,mul_one,add_sub_cancel_left,e] at l
    exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt n.le]; exact l) q.le
  apply le_ciInf
  intro i
  apply le_ciInf
  intro b
  let g := fun x : unitSphere d => m-candidate k b i x
  have c : Continuous g := by cases i <;> simp [g,candidate,height] <;> fun_prop
  have j (x) : g (act (mirror a) x) = g x := by
    have e := mirror_transverse ((pole_height a).trans ha) x
    rw [pole_height,pole_height] at e
    simp [g,candidate,e]
  have w : (fun x => m+t*axisHeight a x-candidate k b i x) =
      (fun x => g x+t*axisHeight a x) := by funext x; unfold g; ring
  apply Real.le_sqrt_of_sq_le
  change _ ≤ weightedMass k (fun x => m+t*axisHeight a x-candidate k b i x)
  rw [w,split_mass _ _ ha c j,mul_pow,Real.sq_sqrt n.le]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

lemma ent_nonneg {f : unitSphere d → ℝ} (c : Continuous f) (n : weightedMass k f = 1) :
    0 ≤ entropy (tiltedLaw d k) (fun x => f x^2) := by
  have i := cont_int ((rho_c k).mul (c.pow 2))
  have j := cont_int ((rho_c k).mul (Real.continuous_mul_log.comp (c.pow 2)))
  have l : (∫ x, ρ k x*f x^2-ρ k x ∂sigma d) ≤
      ∫ x, ρ k x*(f x^2*Real.log (f x^2)) ∂sigma d := by
    refine integral_mono (show Integrable (fun x => ρ k x*f x^2-ρ k x) (sigma d)
      from i.sub (cont_int (rho_c k))) j ?_
    intro x
    change ρ k x*f x^2-ρ k x ≤ ρ k x*(f x^2*Real.log (f x^2))
    rw [← mul_sub_one]
    apply mul_le_mul_of_nonneg_left _ (rho_p _ _).le
    rcases (sq_nonneg (f x)).eq_or_lt with e|e
    · simp [← e]
    have w := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos e) e.le
    rwa [mul_sub,mul_one,mul_inv_cancel₀ e.ne'] at w
  unfold weightedMass at n
  unfold entropy
  rw [n,Real.log_one,mul_zero,sub_zero,integral_tilted_law]
  rw [integral_tilted_law] at n
  rw [integral_sub i (cont_int (rho_c k)),rho_int] at l
  unfold ρ at l
  rwa [n,sub_self] at l

lemma trial_h (a : unitSphere d) (m t : ℝ) :
    isWeakGradient (fun x => m+t*axisHeight a x) (fun x => t • tangentGradient (fun y => ⟪a.val,y⟫) x) := by
  have j := smooth_weak_gradient d (fun y => ⟪a.val,y⟫) (contDiff_const.inner ℝ contDiff_id)
  have h := smooth_weak_gradient d (fun _ => m) contDiff_const
  have e : tangentGradient (fun _ : ambientSpace d => m) = (fun _ => 0) := by funext x; simp [tangentGradient,gradient]
  simpa only [e,zero_add,restrictToSphere,axisHeight] using h.linear j t
end Spectral.StabilityProof
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Spectral.StabilityProof
variable {d : ℕ}

lemma small_trial (M energy p c : ℝ) (h : 0 < M) (l : p < 2) (j : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t^2*M < 1 ∧ 4*t^2*energy < c*(t*Real.sqrt M)^p := by
  have a : 0 < 2-p := sub_pos.mpr l
  have b : 0 < c*(Real.sqrt M)^p := by positivity
  have d : Continuous (fun t : ℝ => t^2*M) := by fun_prop
  have e : Continuous (fun t : ℝ => t^(2-p)*(4*energy)) :=
    (continuous_id.rpow_const (fun _ => Or.inr a.le)).mul continuous_const
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2*M < 1 :=
    (d.continuousWithinAt (x:=0)).eventually (gt_mem_nhds (by norm_num))
  have v : ∀ᶠ t : ℝ in 𝓝[>] 0, t^(2-p)*(4*energy) < c*(Real.sqrt M)^p :=
    (e.continuousWithinAt (x:=0)).eventually (gt_mem_nhds (by simpa [Real.zero_rpow a.ne']))
  obtain ⟨t,ht,m,n⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (u.and v)).exists
  refine ⟨t,ht,m,?_⟩
  have g := mul_lt_mul_of_pos_right n (Real.rpow_pos_of_pos ht p)
  rw [mul_right_comm (t^(2-p)),← Real.rpow_add ht,sub_add_cancel,Real.rpow_two] at g
  rw [Real.mul_rpow ht.le (Real.sqrt_nonneg _)]
  linarith

lemma trial_unit {a : unitSphere d} (ha : height a = 0) (k t : ℝ)
    (j : t^2 * weightedMass k (axisHeight a) < 1) :
    weightedMass k (fun x => Real.sqrt (1-t^2*weightedMass k (axisHeight a))+
      t*axisHeight a x) = 1 := by
  let m := Real.sqrt (1-t^2*weightedMass k (axisHeight a))
  have h : weightedMass k (fun _ : unitSphere d => m) = m^2 := by
    rw [weightedMass,integral_tilted_law,integral_mul_const]
    exact (congrArg (· * m^2) (rho_int d k)).trans (one_mul _)
  rw [split_mass k t ha continuous_const (fun _ => rfl),h]
  unfold m; rw [Real.sq_sqrt (sub_nonneg.mpr j.le),sub_add_cancel]

theorem power (hd : 0 < d) (k : ℝ) (p : ℝ) (l : p < 2) (c : ℝ) (j : 0 < c) :
    ∃ f G, @isWeakGradient d f G ∧ weightedMass k f = 1 ∧ 0 < extremalDistance k f ∧
      2 * weakGap k d f G < c * extremalDistance k f ^ p := by
  let a := transverseAxis (d:=d) ⟨0,hd⟩
  have ha : height a = 0 := height_side _
  let M := weightedMass k (axisHeight a)
  let G := tangentGradient (fun y => ⟪a.val,y⟫)
  have h : 0 < M := ht_pos a k
  obtain ⟨t,pt,b,n⟩ := small_trial M (weightedEnergy k G) p c h l j
  let m := Real.sqrt (1-t^2*M)
  let f := fun x => m+t*axisHeight a x
  have u : weightedMass k f = 1 := trial_unit ha k t b
  have e : extremalDistance k f = t*Real.sqrt M := trial_distance ha k m t pt
  refine ⟨f,fun x => t • G x,trial_h a m t,u,e.symm ▸ mul_pos pt (Real.sqrt_pos.mpr h),?_⟩
  have cf : Continuous f := continuous_const.add (continuous_const.mul (ht_c a))
  have height := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (ent_nonneg cf u)
  unfold weakGap
  simp only [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  unfold weightedEnergy at n
  linarith
end Spectral.StabilityProof
end

section
namespace Spectral

theorem optimal_stability {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 < k) : quadraticStability d k :=
  ⟨StabilityProof.stability hd hk, StabilityProof.power hd k⟩

end Spectral
end

end TiltedSphere
