import TiltedSphere.Symmetry.Comparison

/-! Rewrite the weak inequality as a constrained minimum problem with an even potential. Reduce equality to the classification of positive minimizers by their latitude profiles. -/

noncomputable section
namespace TiltedSphere

section
open Set MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {k : ℝ}
def perturbation (k : ℝ) (f : unitSphere d → ℝ) :=
  -(d:ℝ)/2 * (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂sigma d) -
    k^2/4 * (∫ x, height x ^ 2 * f x ^ 2 ∂sigma d)
def functional (k : ℝ) (v : SobolevPair d) := dirichletEnergy v.2 + perturbation k v.1
def minimumValue (d : ℕ) (k : ℝ) := (d:ℝ)/2 * Real.log (partitionFunction d k) - k^2/4
def isMinimizer (k : ℝ) (v : SobolevPair d) := v ∈ admissible d ∧ ∀ u ∈ admissible d, functional k v ≤ functional k u
def isExponentialMode (k : ℝ) (v : SobolevPair d) :=
  ∃ b s : ℝ, (s=k ∨ s= -k) ∧ ∀ᵐ x ∂sigma d, v.1 x = b*Real.exp (s*height x/2)
def changeOfVariables (k : ℝ) (v : SobolevPair d) (f : unitSphere d → ℝ) :=
  ∃ b : ℝ, ∀ᵐ x ∂sigma d, f x = b*v.1 x*Real.exp (-k*height x/2)

lemma back_lines {v : SobolevPair d} {f : unitSphere d → ℝ} (m : isExponentialMode k v) (b : changeOfVariables k v f) : isExtremal k f := by
  obtain ⟨a,s,hs,h⟩ := m
  obtain ⟨c,l⟩ := b
  refine ⟨c*a,?_⟩
  rcases hs with rfl|e
  · left
    filter_upwards [h,l] with x hx lx
    rw [lx,hx,← mul_assoc,mul_assoc (c*a),← Real.exp_add]
    ring_nf
    simp
  right
  filter_upwards [h,l] with x hx lx
  rw [lx,hx,e,← mul_assoc,mul_assoc (c*a),← Real.exp_add]
  ring_nf

def meridian (k : ℝ) (v : SobolevPair d) :=
  ∃ (u : ℝ → ℝ) (c a ε : ℝ) (y : unitSphere d → ℝ), (ε = 1 ∨ ε = -1) ∧
    ContDiffOn ℝ ∞ u (Icc (-1) 1) ∧
    (let g := fun t => Real.exp (u t / 2)
     ∀ t ∈ Ioo (-1 : ℝ) 1, -((1-t^2)*deriv (deriv g) t - (d:ℝ)*t*deriv g t) =
       d*g t*Real.log (g t)+(c+k^2*t^2/4)*g t) ∧
    (0 < k → ∀ t ∈ Ioo (0 : ℝ) 1, u (-t) < u t) ∧
    (∀ᵐ x ∂sigma d, |y x| ≤ 1 ∧ k*y x = k*height x ∧ v.1 x = a*Real.exp (u (ε*y x)/2))

theorem mode_of_meridian (hd : 0 < d) (hk : 0 ≤ k) {v : SobolevPair d} (m : meridian k v) :
    isExponentialMode k v := by
  obtain ⟨u,c,a,ε,y,o,h,e,n,r⟩ := m
  obtain ⟨s,hs,l⟩ := log_profile_affine (Nat.cast_pos.mpr hd) hk h (log_profile_equation h e) n
  have he : s*ε = k ∨ s*ε = -k := by
    rcases o with rfl|rfl <;> rcases hs with rfl|j <;> simp [*]
  refine ⟨a*Real.exp (u 0/2),s*ε,he,?_⟩
  filter_upwards [r] with x hx
  have i : ε*y x ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul,show |ε| = 1 by rcases o with rfl|rfl <;> norm_num,one_mul]
    exact hx.1
  have j : s*ε*y x = s*ε*height x := by
    rcases he with t|t <;> rw [t] <;> linarith [hx.2.1]
  rw [hx.2.2,l _ i,← mul_assoc s,j,mul_assoc a,← Real.exp_add]
  ring_nf
end

section
open Set MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {k : ℝ}

def smoothWeakGradient (d : ℕ) := ∀ f : ambientSpace d → ℝ, ContDiff ℝ ∞ f → isWeakGradient (TiltedSphere.restrictToSphere f) (tangentGradient f)
def perturbationEstimates (d : ℕ) (k : ℝ) :=
  ∃ q a b : ℝ, 2 < q ∧ (d:ℝ)*(q-2) < 2*q ∧ 0 < a ∧
  (∀ v ∈ admissible d, a*dirichletEnergy v.2-b ≤ functional k v) ∧
  ∀ (u : ℕ → SobolevPair d) (v : SobolevPair d) (C : ℝ),
    (∀ i, u i ∈ admissible d ∧ dirichletEnergy (u i).2 ≤ C) → isWeakGradient v.1 v.2 →
    Tendsto (fun i => ∫ x, |(u i).1 x - v.1 x| ^ q ∂sigma d) atTop (𝓝 0) →
    Tendsto (fun i => perturbation k (u i).1) atTop (𝓝 (perturbation k v.1))
def changeOfMeasure (d : ℕ) (k : ℝ) := ∀ f G, @isWeakGradient d f G →
  (isExtremal k f ∧ weakGap k d f G = 0) ∨
  ∃ v ∈ admissible d, changeOfVariables k v f ∧ ∃ m : ℝ, 0 < m ∧ weakGap k d f G = m*(functional k v-minimumValue d k)
def potential (k c : ℝ) (x : unitSphere d) := c + k^2*height x^2/4
def minimizerRepresentative (k : ℝ) (v : SobolevPair d) (g : ambientSpace d → ℝ) :=
  ContDiff ℝ 2 g ∧ (∀ x : unitSphere d, 0 ≤ g x.val) ∧
  (∫ x : unitSphere d, g x.val ^ 2 ∂sigma d) = 1 ∧ (∀ᵐ x ∂sigma d, |v.1 x| = g x.val) ∧
  eulerLagrange (potential k (functional k v)) g
def minimizerRegularity (d : ℕ) (k : ℝ) :=
  ∀ v : SobolevPair d, isMinimizer k v → ∃ g, minimizerRepresentative k v g
def latitude (g : ambientSpace d → ℝ) (k : ℝ) :=
  ∃ a : unitSphere d, (∀ x, k * TiltedSphere.axisHeight a x = k*height x) ∧
    (∀ x y, TiltedSphere.axisHeight a x = TiltedSphere.axisHeight a y → g x.val = g y.val)
def mirrorPrinciple (d : ℕ) (k : ℝ) := strongMaximumPrinciple d →
  ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g → (∀ x : unitSphere d, 0 < g x.val) →
    latitude g k ∨ ∃ a : unitSphere d, ∃ A B C D, isCrossed a (potential k (functional k v)) A B C D
def coordinateReduction (d : ℕ) (k : ℝ) :=
  ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g → (∀ x : unitSphere d, 0 < g x.val) →
    latitude g k → meridian k v
def modeEvaluation (d : ℕ) (k : ℝ) :=
  ∀ v ∈ admissible d, isExponentialMode k v → functional k v = minimumValue d k
def extremalEvaluation (d : ℕ) (k : ℝ) :=
  ∀ f G, @isWeakGradient d f G → isExtremal k f → weakGap k d f G = 0

theorem exists_minimizer (smooth : smoothWeakGradient d) (compact : rellich d) (est : perturbationEstimates d k) :
    ∃ v : SobolevPair d, isMinimizer k v := by
  have ne : (admissible d).Nonempty := by
    refine ⟨(_, _),smooth (fun _ => 1) contDiff_const,?_⟩
    simp
  obtain ⟨q,a,b,hq,s,p,l,t⟩ := est
  obtain ⟨f,G,h,n,m⟩ := direct_of_rellich ne compact q (perturbation k) a b hq s p
    (fun f G hf hn => l (f,G) ⟨hf,hn⟩)
    (fun f G u V C H hU e => t (fun i => (f i,G i)) (u,V) C
      (fun i => ⟨⟨(H i).1,(H i).2.2⟩,(H i).2.1⟩) hU e)
  exact ⟨(f,G),⟨h,n⟩,fun w hw => m _ _ hw.1 hw.2⟩

theorem minimizer_is_exponential_mode (hd : 0 < d) (hk : 0 ≤ k) (reg : minimizerRegularity d k)
    (mir : mirrorPrinciple d k) (coord : coordinateReduction d k) {v : SobolevPair d} (mv : isMinimizer k v) :
    isExponentialMode k v := by
  obtain ⟨g,b⟩ := reg v mv
  have cv : Continuous (potential (d:=d) k (functional k v)) := by unfold potential height; fun_prop
  have p := positive_el hd b.1 b.2.1 b.2.2.1 cv b.2.2.2.2
  rcases mir (strong_maximum_principle d) v g mv b p with l|⟨a,A,B,C,D,h⟩
  · exact mode_of_meridian hd hk (coord v g mv b p l)
  exact (no_cross hd cv h).elim

theorem theorem_one_of_regular_minimizers (hd : 0 < d) (hk : 0 ≤ k)
    (smooth : smoothWeakGradient d) (compact : rellich d) (est : perturbationEstimates d k)
    (change : changeOfMeasure d k) (reg : minimizerRegularity d k) (mir : mirrorPrinciple d k)
    (coord : coordinateReduction d k) (eval : modeEvaluation d k) (line : extremalEvaluation d k)
    (tests : sharpnessTests d k) : theoremOne d k := by
  obtain ⟨v,mv⟩ := exists_minimizer smooth compact est
  have value := eval v mv.1 (minimizer_is_exponential_mode hd hk reg mir coord mv)
  have lower : isValid d k d := by
    intro f G h
    rcases change f G h with ⟨_,e⟩|⟨u,hu,_,m,p,e⟩
    · exact e.ge
    rw [e,← value]
    exact mul_nonneg p.le (sub_nonneg.mpr (mv.2 _ hu))
  refine ⟨lower,fun r h => valid_le_dimension tests (fun f hf => h _ _ (smooth f hf)),
    fun f G h => ⟨fun zero => ?_,line f G h⟩⟩
  rcases change f G h with ⟨l,_⟩|⟨u,hu,b,m,p,e⟩
  · exact l
  have j := sub_eq_zero.mp ((mul_eq_zero.mp (e.symm.trans zero)).resolve_left p.ne')
  exact back_lines (minimizer_is_exponential_mode hd hk reg mir coord
    ⟨hu,fun w hw => (j.trans value.symm).le.trans (mv.2 _ hw)⟩) b
end

section
open Set MeasureTheory

variable {d : ℕ} {k : ℝ} {V : unitSphere d → ℝ} {A B C D : ambientSpace d → ℝ}
def isSortedPair (V : unitSphere d → ℝ) (s : unitSphere d → ℝ) (A B : ambientSpace d → ℝ) :=
  IsOpen {x | 0 < s x} ∧ IsPreconnected {x | 0 < s x} ∧
  (∃ x, 0 < s x ∧ B x.val < A x.val) ∧
  ∃ m : ambientSpace d → ℝ, ContDiff ℝ 2 m ∧ eulerLagrange V m ∧
    ∀ x : unitSphere d, 0 < s x → m x.val = max (A x.val) (B x.val)
lemma strict_order_of_sorted {s : unitSphere d → ℝ} (cv : Continuous V) (ea : classicalSolution V A)
    (eb : classicalSolution V B) (h : isSortedPair V s A B) :
    ∀ x : unitSphere d, 0 < s x → B x.val < A x.val := by
  obtain ⟨op,conn,⟨p,hp,l⟩,m,c,e,sort⟩ := h
  rcases one_mirror op conn cv ea.1 eb.1 c ea.2.2 eb.2.2 e ea.2.1 eb.2.1 sort with g|g|g
  · exact (l.ne (g p hp).symm).elim
  · exact (l.not_gt (g p hp)).elim
  exact g

def mirrorFrame (a : unitSphere d) (V : unitSphere d → ℝ) (A B C D : ambientSpace d → ℝ) :=
  classicalSolution V A ∧ classicalSolution V B ∧ classicalSolution V C ∧ classicalSolution V D ∧
  isSortedPair V (TiltedSphere.axisHeight a) A B ∧ isSortedPair V height A C ∧
  (∀ x ∈ TiltedSphere.closedWedge a height, TiltedSphere.axisHeight a x = 0 →
    A x.val = B x.val ∧ C x.val = D x.val) ∧
  (∀ x ∈ TiltedSphere.closedWedge a height, height x = 0 → A x.val = C x.val ∧ B x.val = D x.val) ∧
  (∀ x ∈ TiltedSphere.openWedge a height,
    (∃ y, 0 < TiltedSphere.axisHeight a y ∧ A y.val = C x.val ∧ B y.val = D x.val) ∧
    (∃ y : unitSphere d, 0 < height y ∧ A y.val = B x.val ∧ C y.val = D x.val)) ∧
  (TiltedSphere.openWedge a height).Nonempty ∧
  ∃ m r b : ℝ, (∫ x, folded a A B C D x ∂sigma d) = m ∧
    (∀ t : ℝ, r+2*t*m+t^2*b ≤ (1+t^2)*r)

lemma frame_cross {a : unitSphere d} (cv : Continuous V) (h : mirrorFrame a V A B C D) :
    isCrossed a V A B C D := by
  obtain ⟨ea,eb,ec,ed,s,t,side,equator,pair,ne,m,r,b,fold,rot⟩ := h
  have ab := strict_order_of_sorted cv ea eb s
  have ac := strict_order_of_sorted cv ea ec t
  refine ⟨ea,eb,ec,ed,side,equator,fun x _ => ab x,?_,ne,?_⟩
  · intro x q
    obtain ⟨⟨y,hy,y1,y2⟩,⟨u,hu,u1,u2⟩⟩ := pair x q
    exact ⟨by rw [← y1,← y2]; exact ab y hy,ac x q.2,by rw [← u1,← u2]; exact ac u hu⟩
  rw [fold]
  have br : b ≤ r := by linarith [rot 1,rot (-1)]
  let t := m/(1+r-b)
  have e : t*(1+r-b)=m := div_mul_cancel₀ _ (by linarith)
  have l := rot t
  rw [← e] at l
  have z : t^2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr br)]
  have te : t = 0 := by nlinarith
  rw [te,zero_mul] at e
  exact e.symm
end

section
open Set MeasureTheory

variable {d : ℕ} {k : ℝ}
def source (k : ℝ) (v : SobolevPair d) (u : unitSphere d → ℝ) (x : unitSphere d) :=
  -((d:ℝ)*(u x*Real.log (u x)) + potential k (functional k v) x*u x)

def firstVariation (d : ℕ) (k : ℝ) := ∀ v : SobolevPair d, isMinimizer k v →
  ∃ G, weakPoisson (fun x => |v.1 x|) G (source k v (fun x => |v.1 x|))
def holderStep (d : ℕ) (k : ℝ) := ∀ (v : SobolevPair d) G, isMinimizer k v →
  weakPoisson (fun x => |v.1 x|) G (source k v (fun x => |v.1 x|)) →
  ∃ (u : unitSphere d → ℝ) (C α : ℝ), Continuous u ∧ (∀ᵐ x ∂sigma d, |v.1 x| = u x) ∧
    weakPoisson u G (source k v u) ∧ 0 < α ∧ α < 1 ∧
    ∀ x y, |source k v u x - source k v u y| ≤ C * dist x y ^ α

def buildFrame (d : ℕ) (k : ℝ) :=
  ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g → (∀ x : unitSphere d, 0 < g x.val) →
    ¬ latitude g k → ∃ a : unitSphere d, ∃ A B C D, mirrorFrame a (potential k (functional k v)) A B C D

lemma regular_of (vary : firstVariation d k) (holder : holderStep d k) (sch : schauder d) :
    minimizerRegularity d k := by
  intro v m
  obtain ⟨G,h⟩ := vary v m
  obtain ⟨u,C,α,cu,ae,weak,p,l,b⟩ := holder v G m h
  obtain ⟨g,cg,eq,e⟩ := sch _ _ _ _ _ weak p l b
  have co : Continuous (TiltedSphere.restrictToSphere g) := cg.continuous.comp continuous_subtype_val
  have matchU : u = TiltedSphere.restrictToSphere g := (cu.ae_eq_iff_eq co (μ:=sigma d)).mp eq
  have absEq : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val := by filter_upwards [ae,eq] with x hx ex using hx.trans ex
  refine ⟨g,cg,?_,?_,absEq,?_⟩
  · intro x
    by_contra! neg
    have pos := (isOpen_lt co continuous_const).measure_ne_zero (sigma d)
      (show {y | TiltedSphere.restrictToSphere g y < 0}.Nonempty from ⟨x,neg⟩)
    apply pos
    have nonneg : ∀ᵐ y ∂sigma d, 0 ≤ TiltedSphere.restrictToSphere g y := by
      filter_upwards [absEq] with y hy using (abs_nonneg _).trans_eq hy
    simpa only [not_le] using ae_iff.mp nonneg
  · refine Eq.trans (integral_congr_ae ?_) m.1.2
    filter_upwards [absEq] with x hx
    rw [← hx,sq_abs]
  · intro x
    rw [e,source,matchU,neg_neg]
    rfl

theorem theorem_one_of_steps (hd : 0 < d) (hk : 0 ≤ k)
    (smooth : smoothWeakGradient d) (compact : rellich d) (est : perturbationEstimates d k)
    (change : changeOfMeasure d k) (vary : firstVariation d k) (holder : holderStep d k)
    (sch : schauder d) (frame : buildFrame d k) (coord : coordinateReduction d k)
    (eval : modeEvaluation d k) (line : extremalEvaluation d k) (tests : sharpnessTests d k) :
    theoremOne d k := by
  refine theorem_one_of_regular_minimizers hd hk smooth compact est change (regular_of vary holder sch) ?_ coord eval line tests
  intro _ v g m b p
  by_cases h : latitude g k
  · exact Or.inl h
  obtain ⟨a,A,B,C,D,F⟩ := frame v g m b p h
  exact Or.inr ⟨a,A,B,C,D,frame_cross (by unfold potential height; fun_prop) F⟩
end

section
open Set MeasureTheory

variable {d : ℕ} {k : ℝ}

theorem build_frame_iff (hd : 0 < d) : buildFrame d k ↔
    ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g →
      (∀ x : unitSphere d, 0 < g x.val) → latitude g k := by
  constructor
  · intro build v g mv b p
    by_contra n
    obtain ⟨a,A,B,C,D,F⟩ := build v g mv b p n
    have cv : Continuous (potential (d:=d) k (functional k v)) := by unfold potential height; fun_prop
    exact no_cross hd cv (frame_cross cv F)
  · intro axial v g mv b p n
    exact (n (axial v g mv b p)).elim

lemma pole_height (x : unitSphere d) : TiltedSphere.axisHeight (pole d) x = height x := by
  simp [TiltedSphere.axisHeight,pole,height,EuclideanSpace.inner_single_left]
end

end TiltedSphere
