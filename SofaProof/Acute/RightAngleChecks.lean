import SofaProof.Acute.Interfaces
import SofaProof.RightAngle.Bridge

/-!
# Sanity checks at `θ = π/2`

The interface statements of `Interfaces.lean` at `θ = π/2`, proved from sofa-formal (Baek's
proof of the right-angle case). They show that the definitions of `Cap.lean` and
`PolyCap.lean` are not vacuous and agree with Baek's at the right angle.

* `exists_isBalancedMaxCapθ_pi_div_two`: Theorem 6.6.3(a) at `θ = π/2` (Baek's Theorem 3.5.2).
* `IsBalancedMaxCapθ.niche_subset_pi_div_two`: Theorem 6.6.3(b) at `θ = π/2`
  (Baek's Theorem 3.5.4).
* `IsBalancedMaxCapθ.isMax_pi_div_two`: Theorem 6.6.3(c) at `θ = π/2` (Baek's Theorem 3.5.5).
* `sofaConstantLeArea_pi_div_two`: `SofaConstantLeArea` at `θ = π/2`.
* `IsBalancedMaxCapθ.isInjectiveCap_pi_div_two`: Baek's Theorem 6.1.1 for
  `IsBalancedMaxCapθ (π/2) (π/2)`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory

variable {ω : ℝ} {K : Set ℝ²}

theorem exists_isBalancedMaxCapθ_pi_div_two (hω0 : 0 < ω) (hω1 : ω ≤ π / 2) :
    ∃ K, IsBalancedMaxCapθ (π / 2) ω K := by
  obtain ⟨K, hK⟩ := exists_isBalancedMaxCap hω0 hω1
  exact ⟨K, isBalancedMaxCapθ_pi_div_two_iff.2 hK⟩

theorem IsBalancedMaxCapθ.niche_subset_pi_div_two (hK : IsBalancedMaxCapθ (π / 2) ω K)
    (hω0 : 0 < ω) (hω1 : ω ≤ π / 2) : nicheθ (π / 2) ω K ⊆ K := by
  rw [nicheθ_pi_div_two]
  exact (isBalancedMaxCapθ_pi_div_two_iff.1 hK).niche_subset hω0 hω1

theorem IsBalancedMaxCapθ.isMax_pi_div_two (hK : IsBalancedMaxCapθ (π / 2) ω K)
    (hω0 : 0 < ω) (hω1 : ω ≤ π / 2) {K' : Set ℝ²} (hK' : IsCapθ (π / 2) ω K') :
    areaθ (π / 2) ω K' ≤ areaθ (π / 2) ω K := by
  rw [areaθ_pi_div_two, areaθ_pi_div_two]
  exact (isBalancedMaxCapθ_pi_div_two_iff.1 hK).isMax hω0 hω1 (isCapθ_pi_div_two_iff.1 hK')

/-- `SofaConstantLeArea` (the upper half of Theorem 11.3.1) at `θ = π/2`. -/
theorem sofaConstantLeArea_pi_div_two (hK : IsBalancedMaxCapθ (π / 2) (π / 2) K) :
    sofaConstant (π / 2) ≤ ENNReal.ofReal (areaθ (π / 2) (π / 2) K) := by
  have hK' := isBalancedMaxCapθ_pi_div_two_iff.1 hK
  rw [areaθ_pi_div_two, RightAngle.sofaConstant_pi_div_two, MovingSofa.sofaConstant]
  refine iSup₂_le fun s ⟨m, hm⟩ => ?_
  by_cases hvol : ENNReal.ofReal 2.2 ≤ volume s
  · exact volume_le_sofaArea_of_bmc hm hvol hK'
  · push Not at hvol
    refine hvol.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have := hK'.two_point_two_le_sofaArea
    norm_num at this ⊢
    linarith

theorem IsBalancedMaxCapθ.isInjectiveCap_pi_div_two
    (hK : IsBalancedMaxCapθ (π / 2) (π / 2) K) : IsInjectiveCap K :=
  isInjectiveCap_of_balanced (isBalancedMaxCapθ_pi_div_two_iff.1 hK)

end AngledSofa.Acute
