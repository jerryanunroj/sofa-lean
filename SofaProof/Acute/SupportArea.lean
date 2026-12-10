import SofaProof.Acute.CapNiche
import SofaProof.Acute.Functional
import Sofa.TangentCap
import Sofa.CapHalf
import Sofa.DirDerivQ

/-!
# The area of a θ-cap in support data (Lemmas 8.3.1 and 8.3.2)

For a full turn (`ω = θ`, `ε = 0`) write `a(t) = h_K(α(t))` and `b(t) = h_K(β(t))`
(`suppA`, `suppB`) for `t ∈ [0, θ]`. This file proves the area formula of **Lemma 8.3.2**,

  `|K| = ½ ∫_0^θ (a² − a'² + b² − b'²) dt + (k/2)(a(0)² + b(θ)²)`,  `k = cot θ`,

from **Lemma 8.3.1** (`|K| = ½ ∮ (h² − h'²)`, sofa-formal's
`Sofa.volumeReal_eq_integral_sq_sub_sq_of_convex`). The two gaps of the normal set,
`[β(θ), 3π/2]` and `[3π/2, 2π + α(0)]`, are spanned by the floor corners `V_L` and `V_R`
(Lemma 5.3.2(d), `IsCapθ.cornerL_mem`, `IsCapθ.cornerR_mem`): there `h_K = V · u_φ`
(`supportFn_gapL`, `supportFn_gapR`), and each gap contributes `(k/2) b(θ)²`, resp.
`(k/2) a(0)²`.

We also record that `a` and `b` are Lipschitz (`lipschitzWith_suppA`, `lipschitzWith_suppB`),
the regularity used by the functional analysis of `SofaProof/Acute/Functional.lean`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- `a(t) = h_K(α(t))`. -/
def suppA (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := supportFn K (al θ t)

/-- `b(t) = h_K(β(t))`. -/
def suppB (K : Set ℝ²) (t : ℝ) : ℝ := supportFn K (be t)

variable {θ : ℝ} {K : Set ℝ²}

theorem setup_self (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩

/-- A translate of a support function is Lipschitz. -/
theorem lipschitzWith_supportFn_add (hKc : IsCompact K) (hne : K.Nonempty) (c : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fun t => supportFn K (t + c)) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hKc hne
  have hL := lipschitzWith_supportFn hKc hne hR0 hR
  refine ⟨Real.toNNReal R, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  have := hL.dist_le_mul (s + c) (t + c)
  rwa [dist_add_right] at this

theorem lipschitzWith_suppA (hKc : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    ∃ L : NNReal, LipschitzWith L (suppA θ K) :=
  lipschitzWith_supportFn_add hKc hne (π / 2 - θ)

theorem lipschitzWith_suppB (hKc : IsCompact K) (hne : K.Nonempty) :
    ∃ L : NNReal, LipschitzWith L (suppB K) :=
  lipschitzWith_supportFn_add hKc hne (π / 2)

namespace IsCapθ

variable (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K)
include hθ0 hθ1 hK

omit hθ0 hθ1 hK in
theorem cornerL_one_self : cornerL θ θ K 1 = 0 := by
  have h := inner_cornerL_u_al θ θ K
  rwa [al_self, inner_u_pi_div_two] at h

omit hθ0 hθ1 hK in
theorem cornerL_zero_self : cornerL θ θ K 0 = -supportFn K (be θ) / sin θ := by
  rw [cornerL_zero, sub_self, cos_zero, mul_one]

/-- On the left gap `[β(θ), 3π/2]`, `h_K(φ) = V_L · u_φ = V_L,x cos φ`. -/
theorem supportFn_gapL {φ : ℝ} (hφ : φ ∈ Icc (be θ) (3 * π / 2)) :
    supportFn K φ = cornerL θ θ K 0 * cos φ := by
  have hs := setup_self hθ0 hθ1.le
  have hsθ : 0 < sin θ := hs.sin_pos
  have hL := hK.cornerL_mem hs
  have hL1 := cornerL_one_self (θ := θ) (K := K)
  have hL0 := cornerL_zero_self (θ := θ) (K := K)
  set ψ := 3 * π / 2 - φ with hψ
  have hψ0 : 0 ≤ ψ := by linarith [hφ.2]
  have hψ1 : ψ ≤ π - θ := by simp only [be] at hφ; linarith [hφ.1]
  have ec : cos φ = -sin ψ := by
    rw [show φ = (π / 2 - ψ) + π by rw [hψ]; ring, cos_add_pi, cos_pi_div_two_sub]
  have es : sin φ = -cos ψ := by
    rw [show φ = (π / 2 - ψ) + π by rw [hψ]; ring, sin_add_pi, sin_pi_div_two_sub]
  have hsψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have hsθψ : 0 ≤ sin (θ + ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine le_antisymm ?_ ?_
  · refine (supportFn_le_iff hK.isCompact hK.nonempty φ _).2 fun p hp => ?_
    have h1 := hK.inner_le hp (be θ)
    rw [inner_u_be] at h1
    have h2 : 0 ≤ p 1 := (hK.subset_fanθ hp).1
    rw [inner_eq, u_coord_zero, u_coord_one, ec, es, hL0]
    have e : sin (θ + ψ) = sin θ * cos ψ + cos θ * sin ψ := sin_add θ ψ
    have key : (-supportFn K (be θ) / sin θ - p 0) * sin ψ * sin θ ≤ p 1 * cos ψ * sin θ := by
      have : (-supportFn K (be θ) / sin θ - p 0) * sin θ = -supportFn K (be θ) - p 0 * sin θ := by
        field_simp
      rw [mul_right_comm, this]
      nlinarith [mul_le_mul_of_nonneg_right h1 hsψ, mul_nonneg h2 hsθψ]
    have := le_of_mul_le_mul_right key hsθ
    nlinarith
  · have h := hK.inner_le hL φ
    rwa [inner_eq, u_coord_zero, u_coord_one, hL1, zero_mul, add_zero] at h

/-- On the right gap `[3π/2, 2π + α(0)]`, `h_K(φ) = V_R · u_φ = V_R,x cos φ`. -/
theorem supportFn_gapR {φ : ℝ} (hφ : φ ∈ Icc (3 * π / 2) (al θ 0 + 2 * π)) :
    supportFn K φ = cornerR θ K 0 * cos φ := by
  have hs := setup_self hθ0 hθ1.le
  have hsθ : 0 < sin θ := hs.sin_pos
  have hR := hK.cornerR_mem hs
  set ψ := φ - 3 * π / 2 with hψ
  have hψ0 : 0 ≤ ψ := by linarith [hφ.1]
  have hψ1 : ψ ≤ π - θ := by simp only [al] at hφ; linarith [hφ.2]
  have ec : cos φ = sin ψ := by
    rw [show φ = (ψ + π / 2) + π by rw [hψ]; ring, cos_add_pi, cos_add_pi_div_two, neg_neg]
  have es : sin φ = -cos ψ := by
    rw [show φ = (ψ + π / 2) + π by rw [hψ]; ring, sin_add_pi, sin_add_pi_div_two]
  have hsψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have hsθψ : 0 ≤ sin (θ + ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine le_antisymm ?_ ?_
  · refine (supportFn_le_iff hK.isCompact hK.nonempty φ _).2 fun p hp => ?_
    have h1 := hK.inner_le hp (al θ 0)
    rw [inner_u_al, sub_zero] at h1
    have h2 : 0 ≤ p 1 := (hK.subset_fanθ hp).1
    rw [inner_eq, u_coord_zero, u_coord_one, ec, es, cornerR_zero]
    have e : sin (θ + ψ) = sin θ * cos ψ + cos θ * sin ψ := sin_add θ ψ
    have key : (p 0 - supportFn K (al θ 0) / sin θ) * sin ψ * sin θ ≤ p 1 * cos ψ * sin θ := by
      have : (p 0 - supportFn K (al θ 0) / sin θ) * sin θ = p 0 * sin θ - supportFn K (al θ 0) := by
        field_simp
      rw [mul_right_comm, this]
      nlinarith [mul_le_mul_of_nonneg_right h1 hsψ, mul_nonneg h2 hsθψ]
    have := le_of_mul_le_mul_right key hsθ
    nlinarith
  · have h := hK.inner_le hR φ
    rwa [inner_eq, u_coord_zero, u_coord_one, cornerR_one, zero_mul, add_zero] at h

/-- **Lemma 8.3.2** (`ω = θ`, `ε = 0`): with `a = h_K ∘ α`, `b = h_K ∘ β` on `[0, θ]`,
`|K| = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²)`. -/
theorem volume_toReal_eq :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K θ ^ 2) := by
  have hs := setup_self hθ0 hθ1.le
  have hsθ : sin θ ≠ 0 := hs.sin_pos.ne'
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hV := volumeReal_eq_integral_sq_sub_sq_of_convex hKc hK.convex hne (al θ 0)
  set F : ℝ → ℝ := fun t => supportFn K t ^ 2 - edgeMax K t ^ 2 with hF
  have hi : ∀ x y : ℝ, IntervalIntegrable F volume x y :=
    fun x y => (((continuous_supportFn hKc hne).pow 2).intervalIntegrable x y).sub
      (intervalIntegrable_edgeMax_sq hKc hne x y)
  have hpi := pi_pos
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (π / 2))
    (hi (π / 2) (be θ))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (be θ))
    (hi (be θ) (3 * π / 2))
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (3 * π / 2))
    (hi (3 * π / 2) (al θ 0 + 2 * π))
  -- the gaps
  have hL := integral_sq_sub_sq_of_eq_cos hKc hne (a := be θ) (b := 3 * π / 2)
    (c := cornerL θ θ K 0) (by simp only [be]; linarith)
    fun t ht => hK.supportFn_gapL hθ0 hθ1 ht
  have hR := integral_sq_sub_sq_of_eq_cos hKc hne (a := 3 * π / 2) (b := al θ 0 + 2 * π)
    (c := cornerR θ K 0) (by simp only [al]; linarith)
    fun t ht => hK.supportFn_gapR hθ0 hθ1 ht
  have e32 : sin (3 * π / 2) * cos (3 * π / 2) = 0 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; ring
  have eb : sin (be θ) * cos (be θ) = -(cos θ * sin θ) := by
    simp only [be]; rw [sin_add_pi_div_two, cos_add_pi_div_two]; ring
  have ea : sin (al θ 0 + 2 * π) * cos (al θ 0 + 2 * π) = cos θ * sin θ := by
    rw [sin_add_two_pi, cos_add_two_pi]
    simp only [al, zero_add]; rw [sin_pi_div_two_sub, cos_pi_div_two_sub]
  rw [e32, eb] at hL
  rw [e32, ea] at hR
  rw [cornerL_zero_self (θ := θ) (K := K)] at hL
  rw [cornerR_zero] at hR
  -- the two arcs
  have hA : ∫ t in (al θ 0)..(π / 2), F t =
      ∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (π / 2 - θ) (a := 0) (b := θ)
    rw [show (0 : ℝ) + (π / 2 - θ) = al θ 0 by simp [al], show θ + (π / 2 - θ) = π / 2 by ring]
      at this
    rw [← this]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂volume, deriv (suppA θ K) t = edgeMax K (al θ t) :=
      ae_deriv_supportFn_add hKc hne (π / 2 - θ)
    filter_upwards [h1] with t ht _
    rw [ht]; rfl
  have hB : ∫ t in (π / 2)..(be θ), F t =
      ∫ t in (0 : ℝ)..θ, (suppB K t ^ 2 - deriv (suppB K) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (π / 2) (a := 0) (b := θ)
    rw [zero_add] at this
    rw [show be θ = θ + π / 2 from rfl, ← this]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂volume, deriv (suppB K) t = edgeMax K (be t) :=
      ae_deriv_supportFn_add hKc hne (π / 2)
    filter_upwards [h1] with t ht _
    rw [ht]; rfl
  -- integrability on `[0, θ]`
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have hca := hLa.continuous
  have hcb := hLb.continuous
  have hda : ∀ t ∈ Icc (0 : ℝ) θ, |deriv (suppA θ K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLa
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc (0 : ℝ) θ, |deriv (suppB K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hz : ∀ t ∈ Icc (0 : ℝ) θ, |(fun _ : ℝ => (0 : ℝ)) t| ≤ La + Lb := fun t _ => by
    simp only [abs_zero]; positivity
  have hIa : IntervalIntegrable (fun t => suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) volume 0 θ :=
    Fn.intervalIntegrable_of_bdd hθ0.le (fun p : ℝ × ℝ × ℝ × ℝ => suppA θ K p.1 ^ 2 - p.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hIb : IntervalIntegrable (fun t => suppB K t ^ 2 - deriv (suppB K) t ^ 2) volume 0 θ :=
    Fn.intervalIntegrable_of_bdd hθ0.le (fun p : ℝ × ℝ × ℝ × ℝ => suppB K p.1 ^ 2 - p.2.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hsum := intervalIntegral.integral_add hIa hIb
  rw [Measure.real] at hV
  rw [hV, ← s3, ← s2, ← s1, hA, hB, hL, hR]
  have e : ∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
      suppB K t ^ 2 - deriv (suppB K) t ^ 2) =
      ∫ t in (0 : ℝ)..θ, ((suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) +
        (suppB K t ^ 2 - deriv (suppB K) t ^ 2)) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [e, hsum]
  generalize (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2)) = I1
  generalize (∫ t in (0 : ℝ)..θ, (suppB K t ^ 2 - deriv (suppB K) t ^ 2)) = I2
  simp only [suppA, suppB]
  field_simp
  ring

end IsCapθ

end AngledSofa.Acute
