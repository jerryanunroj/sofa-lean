import SofaProof.ObtuseFive.PivotIface1

/-!
# First variations at the interface (Section 16.4.3, "Regularity at the switch")

At a root `p₀` on the interface `ψ = θ/2` the mismatch `Δ` vanishes. We compute the first
variations of both systems in terms of `dΔ`:

* `dJG = e^{k(ψ - φ)} dΔ` and `dJO = s dΔ`. For the latter the middle arms meet at
  `θ - ψ` and at `ψ`, and the two rates agree: `2 s gII'(θ/2) + Q = 0` with
  `Q = (c + 1/2)(f + g) + τ - s`, which is `2 Y'(L⁻) = -(1 + 2 e w)/s = (G - F)'` in the
  paper's words;
* `d MIG = d MIO + (K_I/s) dΔ` and `d MRG = d MRO + (K_R/s) dΔ`, since the integral over the
  folded middle piece `[ψ, θ - ψ]` is of second order (`hasFDerivAt_RW`).

So `dPhiG = B ∘ dPhiO` with an invertible lower-triangular `B` (`fderiv_PhiG_eq`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology Asymptotics AngledSofa.FivePhase
open scoped Interval

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- A product `f g` with `f(x) = 0`, `f` differentiable and `g` continuous at `x` has the
derivative `g(x) f'(x)`. -/
theorem hasFDerivAt_mul_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (h0 : f x = 0)
    (hg : ContinuousAt g x) : HasFDerivAt (fun y => f y * g y) (g x • f') x := by
  refine HasFDerivAt.of_isLittleO ?_
  have e : (fun y => f y * g y - f x * g x - (g x • f') (y - x)) =
      fun y => (f y - f x - f' (y - x)) * g y + f' (y - x) * (g y - g x) := by
    funext y
    simp only [h0, smul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 : (fun y => (f y - f x - f' (y - x)) * g y) =o[𝓝 x] fun y => y - x := by
    have a := hf.isLittleO.norm_right
    have b : g =O[𝓝 x] (fun _ => (1 : ℝ)) := hg.tendsto.isBigO_one ℝ
    have := a.mul_isBigO b
    simp only [mul_one] at this
    exact this.of_norm_right
  have h2 : (fun y => f' (y - x) * (g y - g x)) =o[𝓝 x] fun y => y - x := by
    have a := (f'.isBigO_sub (𝓝 x) x).norm_right
    have b : (fun y => g y - g x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hg.tendsto)
    have := a.mul_isLittleO b
    simp only [mul_one] at this
    exact this.of_norm_right
  exact h1.add h2

theorem norm_le_of_P {p p0 : P} :
    |p.1 - p0.1| ≤ ‖p - p0‖ ∧ |p.2.1 - p0.2.1| ≤ ‖p - p0‖ ∧ |p.2.2.1 - p0.2.2.1| ≤ ‖p - p0‖ ∧
      |p.2.2.2 - p0.2.2.2| ≤ ‖p - p0‖ := by
  have h1 := norm_fst_le (p - p0)
  have h2 := norm_snd_le (p - p0)
  have h3 := norm_fst_le (p - p0).2
  have h4 := norm_snd_le (p - p0).2
  have h5 := norm_fst_le (p - p0).2.2
  have h6 := norm_snd_le (p - p0).2.2
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h3.trans h2, h5.trans (h4.trans h2), h6.trans (h4.trans h2)⟩

/-- **The integral over the folded middle piece is of second order** at a point where the
piece is empty and its integrand vanishes. -/
theorem hasFDerivAt_fold {H : P × ℝ → ℝ} {p0 : P} (hψ : p0.2.2.1 = p0.1 / 2)
    (hH : ContinuousAt H (p0, p0.1 / 2)) (hH0 : H (p0, p0.1 / 2) = 0) :
    HasFDerivAt (fun p : P => ∫ t in p.2.2.1..p.1 - p.2.2.1, H (p, t)) (0 : P →L[ℝ] ℝ) p0 := by
  refine HasFDerivAt.of_isLittleO ?_
  have hz : (∫ t in p0.2.2.1..p0.1 - p0.2.2.1, H (p0, t)) = 0 := by
    rw [show p0.1 - p0.2.2.1 = p0.2.2.1 by rw [hψ]; ring, intervalIntegral.integral_same]
  simp only [hz, sub_zero, zero_apply]
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.mp hH (ε / 3) (by positivity)
  filter_upwards [Metric.ball_mem_nhds p0 (half_pos hδ)] with p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  obtain ⟨n1, -, n3, -⟩ := norm_le_of_P (p := p) (p0 := p0)
  have a1 := abs_le.mp n1
  have a3 := abs_le.mp n3
  have hb : ∀ t ∈ Ι p.2.2.1 (p.1 - p.2.2.1), ‖H (p, t)‖ ≤ ε / 3 := by
    intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [mem_uIcc] at ht'
    have htd : |t - p0.1 / 2| < δ := by
      rw [abs_lt]
      constructor <;> rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        linarith [a1.1, a1.2, a3.1, a3.2]
    have hd : dist (p, t) (p0, p0.1 / 2) < δ := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
      exact ⟨by linarith, htd⟩
    have := hδH hd
    rw [hH0, dist_zero_right] at this
    exact this.le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |p.1 - p.2.2.1 - p.2.2.1| ≤ 3 * ‖p - p0‖ := by
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
  calc ‖∫ t in p.2.2.1..p.1 - p.2.2.1, H (p, t)‖ ≤ ε / 3 * |p.1 - p.2.2.1 - p.2.2.1| := hI
    _ ≤ ε / 3 * (3 * ‖p - p0‖) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = ε * ‖p - p0‖ := by ring

end AngledSofa.ObtuseFive
