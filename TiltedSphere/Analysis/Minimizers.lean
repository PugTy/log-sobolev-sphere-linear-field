import TiltedSphere.Main.TheoremOne

/-! Classify the minimizers of the quadratic functional. Compare every admissible pair with the resulting minimum value. -/

namespace TiltedSphere

variable {d : ℕ} {k : ℝ} {u : SobolevPair d}

lemma classify_minimizer (hd : 0 < d) (hk : 0 ≤ k) (m : isMinimizer k u) : isExponentialMode k u := by
  have reg := regular_of_variation hd (first_variation hd k)
  have frame := (order_iff hd).mpr (order_regular hd hk reg)
  refine minimizer_is_exponential_mode hd hk reg ?_ (coordinate_reduction hd hk) m
  exact fun _ v g mv h pos => Or.inl ((build_frame_iff hd).mp frame v g mv h pos)

lemma minimum_value_le (hd : 0 < d) (hk : 0 ≤ k) (m : u ∈ admissible d) : minimumValue d k ≤ functional k u := by
  obtain ⟨v,hv⟩ := exists_minimizer (smooth_weak_gradient d) (rellich_compactness hd) (perturbation_estimates hd k)
  rw [← evaluate_modes d k v hv.1 (classify_minimizer hd hk hv)]
  exact hv.2 _ m

end TiltedSphere
