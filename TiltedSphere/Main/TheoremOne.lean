import TiltedSphere.Analysis.FirstVariation

/-! Classify minimizers by their ordered profiles. Combine the variational bound with the sharp tests to prove Theorem 1. -/

noncomputable section
namespace TiltedSphere

theorem profile_of_minimum {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) :
    ∀ (v : SobolevPair d) g, isMinimizer k v → minimizerRepresentative k v g →
      (∀ x : unitSphere d, 0 < g x.val) → latitude g k → fixedSign v ∧ orderedLog g k :=
  profile_using_variation hd hk (first_variation hd k)

variable {d : ℕ} {k : ℝ}

theorem coordinate_reduction (hd : 0 < d) (hk : 0 ≤ k) : coordinateReduction d k :=
  (coordinate_iff hd hk).mpr (profile_of_minimum hd hk)

/-- Theorem 1. For d ≥ 1 and κ ≥ 0, every real f ∈ H¹(𝕊ᵈ) satisfies
d Ent_ν(f²) ≤ 2 ∫ |∇f|² dν, and d is optimal.
For κ > 0 equality holds exactly for f = c and f = c exp(−κz), c ∈ ℝ.
For κ = 0 these families coincide, leaving only constants.

* `ambientSpace d` is ℝᵈ⁺¹ and `unitSphere d` is its unit sphere 𝕊ᵈ.
* `sigma d` is uniform probability σ and `height x` is height in coordinate zero.
* `k` is κ and `partitionFunction d k` is ∫ exp(κz) dσ.
* `tiltedLaw d k` is ν, with density exp(κz)/Z relative to σ.
* `entropy μ F` is Ent_μ(F) = ∫ F log F dμ − (∫ F dμ) log(∫ F dμ).
* `tangentGradient φ` projects the ambient gradient of the smooth test φ onto the tangent plane.
* `isWeakGradient f G` expresses f ∈ H¹ with weak gradient G via tangency, L² and integration by parts.
* `weakGap k r f G` is 2 ∫ |G|² dν − r Ent_ν(f²).
* `isValid d k r` requires this deficit to be nonnegative for every such pair.
* `isExtremal k f` gives the two equality families up to σ-almost everywhere equality.
* `theoremOne d k` asserts validity at d, the upper bound r ≤ d for every valid r,
  and the equivalence between zero deficit and membership in the equality families. -/
theorem sharp_log_sobolev {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) : theoremOne d k :=
  theorem_one_of_steps hd hk (smooth_weak_gradient d) (rellich_compactness hd) (perturbation_estimates hd k)
    (change_of_measure hd k) (first_variation hd k) (holder_step hd k) (schauder_regularity hd)
    ((order_iff hd).mpr (order_regular hd hk (regular_of_variation hd (first_variation hd k))))
    (coordinate_reduction hd hk) (evaluate_modes d k) (evaluate_extremals d k) (sharpness_tests hd k)

end TiltedSphere
