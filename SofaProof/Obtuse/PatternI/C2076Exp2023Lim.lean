import SofaProof.Obtuse.PatternI.C2076Exp2023Node

/-!
# Theorem 20.2.3(b): the expansion of the node bounds in `δ`

The node bounds of `C2076Exp2023Node.lean` are exact. Their expansion in the mesh size
`δ → 0⁺` is `ℓ⁺/δ → −sG/sin θ`, `ℓ⁻/δ → sG/sin θ`, `2 tan(δ/2)/δ → 1`, so that the bound
`max(L + e, (L + e + 2T)/2)` divided by `δ` tends to `max(L₀, (L₀ + 1)/2)`. This is the passage
from the exact bounds to (20.5) in the proof of Theorem 20.2.3(b). The file also proves the
uniform a priori bound `O(δ)` of the node bounds.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Filter Topology

theorem tanH_eq_half {x : ℝ} (hs : sin (x / 2) ≠ 0) (hc : cos (x / 2) ≠ 0) :
    tanH x = sin (x / 2) / cos (x / 2) := by
  have e1 : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h1 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    have h2 := sin_sq_add_cos_sq (x / 2)
    linarith
  have e2 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [tanH, e1, e2]
  field_simp
  ring

section Limits

variable {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
include hδ

theorem tendsto_zero_of_right : Tendsto δ l (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds

theorem eventually_pos_of_right : ∀ᶠ i in l, 0 < δ i := hδ.eventually self_mem_nhdsWithin

theorem tendsto_sin_div : Tendsto (fun i => sin (δ i) / δ i) l (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  simp only [zero_add, sin_zero, sub_zero, cos_zero, smul_eq_mul] at h
  refine (h.comp hδ).congr fun i => ?_
  simp [div_eq_inv_mul]

theorem tendsto_one_sub_cos_div : Tendsto (fun i => (1 - cos (δ i)) / δ i) l (𝓝 0) := by
  have h := (Real.hasDerivAt_cos 0).tendsto_slope_zero_right
  simp only [zero_add, cos_zero, sin_zero, neg_zero, smul_eq_mul] at h
  have h' := (h.comp hδ).neg
  rw [neg_zero] at h'
  refine h'.congr fun i => ?_
  simp only [Function.comp]
  rw [div_eq_inv_mul]; ring

theorem tendsto_tanH_div : Tendsto (fun i => tanH (δ i) / δ i) l (𝓝 (1 / 2)) := by
  have hδ2 : Tendsto (fun i => δ i / 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_zero_of_right hδ).div_const 2
      rwa [zero_div] at this
    · filter_upwards [eventually_pos_of_right hδ] with i hi
      exact half_pos hi
  have hs := tendsto_sin_div hδ2
  have hc : Tendsto (fun i => cos (δ i / 2)) l (𝓝 1) := by
    have := ((continuous_cos.tendsto 0).comp (tendsto_zero_of_right hδ2))
    rwa [cos_zero] at this
  have hlim : Tendsto (fun i => (1 / 2) * (sin (δ i / 2) / (δ i / 2)) / cos (δ i / 2)) l
      (𝓝 ((1 / 2) * 1 / 1)) := (hs.const_mul _).div hc one_ne_zero
  rw [mul_one, div_one] at hlim
  refine hlim.congr' ?_
  have hsmall : ∀ᶠ i in l, δ i / 2 < π / 2 := by
    have := (tendsto_zero_of_right hδ2).eventually (gt_mem_nhds (half_pos pi_pos))
    exact this
  filter_upwards [eventually_pos_of_right hδ, hsmall] with i hi hi2
  have hs0 : sin (δ i / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (half_pos hi) (by linarith [pi_pos])).ne'
  have hc0 : cos (δ i / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hi2⟩).ne'
  rw [tanH_eq_half hs0 hc0]
  field_simp

theorem tendsto_tanH : Tendsto (fun i => tanH (δ i)) l (𝓝 0) := by
  have h := (tendsto_tanH_div hδ).mul (tendsto_zero_of_right hδ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  field_simp

theorem tendsto_lp_div {X : ι → ℝ} {X0 θ : ℝ} (hX : Tendsto X l (𝓝 X0)) (hθ : sin θ ≠ 0) :
    Tendsto (fun i => ((1 - cos (δ i) - sin (δ i) * X i) / sin (θ + δ i)) / δ i) l
      (𝓝 (-X0 / sin θ)) := by
  have hs : Tendsto (fun i => sin (θ + δ i)) l (𝓝 (sin θ)) := by
    have := (continuous_sin.tendsto (θ + 0)).comp ((tendsto_zero_of_right hδ).const_add θ)
    rwa [add_zero] at this
  have h : Tendsto (fun i => ((1 - cos (δ i)) / δ i - sin (δ i) / δ i * X i) / sin (θ + δ i)) l
      (𝓝 ((0 - 1 * X0) / sin θ)) :=
    ((tendsto_one_sub_cos_div hδ).sub ((tendsto_sin_div hδ).mul hX)).div hs hθ
  rw [zero_sub, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  field_simp

theorem tendsto_lm_div {Y : ι → ℝ} {Y0 θ : ℝ} (hY : Tendsto Y l (𝓝 Y0)) (hθ : sin θ ≠ 0) :
    Tendsto (fun i => ((1 - cos (δ i) + sin (δ i) * Y i) / sin (θ - δ i)) / δ i) l
      (𝓝 (Y0 / sin θ)) := by
  have hs : Tendsto (fun i => sin (θ - δ i)) l (𝓝 (sin θ)) := by
    have := (continuous_sin.tendsto (θ - 0)).comp ((tendsto_zero_of_right hδ).const_sub θ)
    rwa [sub_zero] at this
  have h : Tendsto (fun i => ((1 - cos (δ i)) / δ i + sin (δ i) / δ i * Y i) / sin (θ - δ i)) l
      (𝓝 ((0 + 1 * Y0) / sin θ)) :=
    ((tendsto_one_sub_cos_div hδ).add ((tendsto_sin_div hδ).mul hY)).div hs hθ
  rw [zero_add, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  field_simp

theorem tendsto_max0_div {L : ι → ℝ} {L0 : ℝ} (hL : Tendsto (fun i => L i / δ i) l (𝓝 L0)) :
    Tendsto (fun i => max 0 (L i) / δ i) l (𝓝 (max 0 L0)) := by
  refine (tendsto_const_nhds.max hL).congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  rw [← max_div_div_right hi.le, zero_div]

theorem tendsto_max_div {L L' : ι → ℝ} {L0 L0' : ℝ} (hL : Tendsto (fun i => L i / δ i) l (𝓝 L0))
    (hL' : Tendsto (fun i => L' i / δ i) l (𝓝 L0')) :
    Tendsto (fun i => max (L i) (L' i) / δ i) l (𝓝 (max L0 L0')) := by
  refine (hL.max hL').congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  rw [← max_div_div_right hi.le]

theorem tendsto_nb2_div {L e : ι → ℝ} {L0 : ℝ} (hL : Tendsto (fun i => L i / δ i) l (𝓝 L0))
    (he : Tendsto (fun i => e i / δ i) l (𝓝 0)) :
    Tendsto (fun i => nb2 (L i) (e i) (δ i) / δ i) l (𝓝 (max L0 ((L0 + 1) / 2))) := by
  have h1 := hL.add he
  have h2 := ((h1.add ((tendsto_tanH_div hδ).const_mul 2)).div_const 2)
  rw [add_zero] at h1 h2
  rw [mul_one_div_cancel two_ne_zero] at h2
  refine (h1.max h2).congr' ?_
  filter_upwards [eventually_pos_of_right hδ] with i hi
  rw [nb2, ← max_div_div_right hi.le]
  congr 1
  · field_simp
  · field_simp

/-- A limit of `B/δ` gives an eventual bound `B ≤ (L₀ + η) δ`. -/
theorem eventually_le_mul {B : ι → ℝ} {L0 : ℝ} (hB : Tendsto (fun i => B i / δ i) l (𝓝 L0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, B i ≤ (L0 + η) * δ i := by
  filter_upwards [hB.eventually (gt_mem_nhds (lt_add_of_pos_right L0 hη)),
    eventually_pos_of_right hδ] with i hi hpos
  rw [div_lt_iff₀ hpos] at hi
  exact hi.le

end Limits

/-! ## The uniform a priori bound -/

theorem one_sub_cos_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 - cos x ≤ x := by
  have := one_sub_sq_div_two_le_cos (x := x)
  nlinarith

theorem tanH_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : tanH x ≤ x := by
  have hπ : x ≤ π / 2 := by linarith [pi_gt_three]
  have hs : 2 / π * x ≤ sin x := mul_le_sin h0.le hπ
  have hs0 : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hc := one_sub_sq_div_two_le_cos (x := x)
  rw [tanH, div_le_iff₀ hs0]
  have hpi : 2 / π * x * x ≥ x * x / 2 := by
    have : 2 / π ≥ 1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
    nlinarith
  nlinarith

theorem tanH_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 ≤ tanH x :=
  div_nonneg (by linarith [cos_le_one x]) (sin_pos_of_pos_of_lt_pi h0 h1).le

/-- The uniform bound of `ℓ^±`: if `|X| ≤ A` and the denominator is at least `s/2`, then
`(1 − cos δ ± sin δ X)/D ≤ 2(1 + A)δ/s`. -/
theorem ell_le {δ X A D s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : |X| ≤ A) (hs : 0 < s)
    (hD : s / 2 ≤ D) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (1 - cos δ + σ * (sin δ * X)) / D ≤ 2 * (1 + A) / s * δ := by
  have hD0 : 0 < D := by linarith
  have h1 := one_sub_cos_le hδ0.le hδ1
  have h2 : |σ * (sin δ * X)| ≤ δ * A := by
    rw [abs_mul, abs_mul]
    have : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [this, one_mul]
    have hsin : |sin δ| ≤ δ := by
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [pi_gt_three]))]
      exact sin_le hδ0.le
    exact mul_le_mul hsin hX (abs_nonneg _) hδ0.le
  have hA : 0 ≤ A := (abs_nonneg X).trans hX
  have h3 : 1 - cos δ + σ * (sin δ * X) ≤ δ * (1 + A) := by
    have := le_abs_self (σ * (sin δ * X)); nlinarith
  rw [div_le_iff₀ hD0]
  have h4 : 0 ≤ 2 * (1 + A) / s * δ := by positivity
  by_cases hn : 1 - cos δ + σ * (sin δ * X) ≤ 0
  · nlinarith
  · push Not at hn
    calc 1 - cos δ + σ * (sin δ * X) ≤ δ * (1 + A) := h3
      _ = 2 * (1 + A) / s * δ * (s / 2) := by field_simp
      _ ≤ 2 * (1 + A) / s * δ * D := by gcongr

/-- The uniform bound of the two-neighbor bound. -/
theorem nb2_le {L e δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL0 : 0 ≤ L) (_he0 : 0 ≤ e)
    (hL : L ≤ B * δ) (he : e ≤ δ) : nb2 L e δ ≤ (B + 2) * δ := by
  have hT := tanH_le hδ0 hδ1
  have hT0 := tanH_nonneg hδ0 (by linarith [pi_gt_three])
  unfold nb2
  apply max_le <;> nlinarith

end AngledSofa.Obtuse.PatternI.C2076.E2023
