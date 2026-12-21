import TiltedSphere.Basic.Stability
import TiltedSphere.Basic.HeightField
import TiltedSphere.Basic.Spins

/-! The results of the paper, stated as propositions. This file imports only the definitions and Mathlib, so the statements can be checked without reading any proof. -/

namespace TiltedSphere
open MeasureTheory Set HeightField Spin
open scoped ContDiff Classical

/-- Theorem 1. For d ≥ 1 and κ ≥ 0, write dν = e^{κz} dσ / Z(κ) on the unit sphere S^d. Then d·Ent_ν(f²) ≤ 2∫|∇f|² dν for every f in H¹, the constant d is the largest possible, and equality holds exactly when f = c or f = c·e^{−κz} almost everywhere. -/
def sharpInequality : Prop :=
  ∀ {d : ℕ} {k : ℝ}, 0 < d → 0 ≤ k → theoremOne d k

/-- Lemma (localization). Let T, F, V be continuous on a compact interval I, with V concave. If every point mass and every law proportional to e^{kz} dz on a subinterval satisfies πT = 0 ⇒ πF ≤ 0, then so does the law proportional to e^{V} dz on I. -/
def localizationPrinciple : Prop :=
  HeightField.intervalLocalization

/-- Theorem (other height fields). For ρ > 0 and a smooth field V on [−1, 1], let B = 2((1−z²)V'' − d z V' + ρV) + (1−z²)V'². If B' ≤ 0 and B'(z) + B'(−z) ≤ 0 on (0, 1), the second strictly somewhere, or if ρ = d and B = C − b z² with b ≥ 0, then 4∫|∇f|² dμ − 2ρ Ent_μ(f²) attains its minimum at unit mass and every minimiser depends on the height only. If moreover ρ = d and V is concave, the inequality d·Ent_μ(f²) ≤ 2∫|∇f|² dμ holds. -/
def heightFieldTheorem : Prop :=
  ∀ {d : ℕ} {V : ℝ → ℝ}, 0 < d → ∀ {ρ : ℝ}, 0 < ρ →
    ContDiffOn ℝ ∞ V (Icc (-1) 1) →
    (fieldSigns (fieldPotential d ρ V) ∨ (ρ = d ∧ fieldQuadratic (fieldPotential d ρ V))) →
    widerConclusion d ρ V

/-- Theorem 4 (stability). For d ≥ 1 and κ > 0 there is c > 0 such that the deficit 4∫|∇f|² dν − 2d·Ent_ν(f²) is at least c·R(f)² for every f of unit mass, where R(f) is the L²(ν) distance to the union of the two lines of extremals. No power below two works. -/
def optimalStability : Prop :=
  ∀ {d : ℕ} {k : ℝ}, 0 < d → 0 < k → Spectral.quadraticStability d k

/-- Lemma 5. For κ ≠ 0 the spectral gap of ν is strictly larger than d. -/
def strictGap : Prop :=
  ∀ {d : ℕ} {k : ℝ}, 0 < d → k ≠ 0 → Spectral.spectralGap d k

/-- Moment Theorem, one axis. For h = f² of unit uniform mass and every unit vector e, the deficit is at least sup over k ≥ 0 of 2d·log Z(k) − k²(1 − ∫(e·ξ)² h dσ). -/
def oneAxisBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {v : SobolevPair d}, v ∈ admissible d →
    ∀ a : unitSphere d, momentSupport d (axisMoment v.1 a) ≤ deficit v

/-- One spin. The largest instantaneous entropy dissipation rate of the diffusion with generator Δ + κ∇z·∇ is 2d, for every field κ ≥ 0. (The paper's statement for all times t follows by integrating in time; that step is not formalised.) -/
def optimalDissipation : Prop :=
  ∀ {d : ℕ} {k : ℝ}, 0 < d → 0 ≤ k → IsGreatest {r | entropyRate d k r} (2*d)

/-- Exponents below two. For 1 ≤ q < 2 the interpolation inequality between the Poincaré and log-Sobolev forms (Section 'Exponents in a nonzero field' of the paper) holds for every κ ≥ 0. -/
def subquadraticExponents : Prop :=
  ∀ {d : ℕ} {k q : ℝ}, 0 < d → 0 ≤ k → 1 ≤ q → q < 2 →
    ∀ f G, @isWeakGradient d f G → beck k q f G

/-- Exponents above two. For every q > 2 and κ > 0 the same interpolation inequality fails for some smooth function. -/
def superquadraticFailure : Prop :=
  ∀ {d : ℕ} {k q : ℝ}, 0 < d → 0 < k → 2 < q →
    ∃ f : ambientSpace d → ℝ, ContDiff ℝ ∞ f ∧ ¬ beck k q (fun x => f x.val) (tangentGradient f)

/-- Flocking. For noise strength D ≥ 0 the entropy production of the normalised density is at least 2Dd times its entropy, at each fixed time. -/
def instantaneousFlocking : Prop :=
  ∀ {d : ℕ} {k : ℝ}, 0 < d → 0 ≤ k → ∀ D : ℝ, 0 ≤ D →
    ∀ f G, @isWeakGradient d f G → (∫ x, f x ^ 2 ∂tiltedLaw d k) = 1 →
      2*D*d*(∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂tiltedLaw d k) ≤ D*loss k G

/-- Lipschitz tilt. If g is L-Lipschitz on S^{n−1}, n = d + 1, then for every field a the mean of the spin under the tilted law moves by at most L/n. -/
def lipschitzTilt : Prop :=
  ∀ {d : ℕ}, 0 < d → tiltStatement d

/-- The constant L/n in the Lipschitz tilt cannot be improved. -/
def optimalTilt : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ c : ℝ, c < 1/((d:ℝ)+1) →
    ∃ (g : unitSphere d → ℝ) (L : ℝ), 0 < L ∧ (∀ s t, |g s - g t| ≤ L * dist s t) ∧
      c*L < ‖mean 0 g - mean 0 (0 : unitSphere d → ℝ)‖

/-- Partition function. log Z(t) ≤ t²/(2n) with n = d + 1. -/
def partitionBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ t : ℝ, Real.log (partitionFunction d t) ≤ t^2/(2*((d:ℝ)+1))

/-- Many spins, entropy factorization. For a separately affine interaction of width b, (1 − b/n)·Ent_μ(f) ≤ Σ_i ∫ Ent_{μ_i}(f) dμ for positive Lipschitz f. -/
def entropyFactorization : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ {b : ℝ} (U : configuration d N → ℝ), system U b → factor U b

/-- Theorem (many spins). For b < n the system satisfies (n − 1)(1 − b/n)·Ent_μ(F²) ≤ 2∫Σ_i|∇_i F|² dμ, and over all sizes and all such systems the best uniform constant is exactly (n − 1)·max(1 − b/n, 0). -/
def uniformSpinBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {b : ℝ}, 0 ≤ b →
    IsGreatest {r | allSizes d b r} (bound d b)

/-- Gauge example. For SU(2) lattice gauge fields with plaquettes of length m ∈ {3, 4}, each link in at most six plaquettes, and 6(m − 1)β < 4, the log-Sobolev constant is at least 3(1 − 6(m − 1)β/4). The face lengths and incidence bounds are hypotheses here; the infinite-volume measure is not constructed. -/
def wilsonBound : Prop :=
  ∀ {N m P : ℕ}, (m = 4 ∨ m = 3) → ∀ p : Fin P → Fin m → Fin N,
    (∀ a, Function.Injective (p a)) →
    (∀ i, (Finset.univ.filter fun a => i ∈ Set.range (p a)).card ≤ 6) →
    ∀ (rev : Fin P → Fin m → Bool) (u : Fin N → ambientSpace 3) (β : ℝ),
    0 ≤ β → 6*((m:ℝ)-1)*β < 4 →
      spinLSI (wilson p rev u β) (3*(1-6*((m:ℝ)-1)*β/4))

end TiltedSphere
