import SofaProof.Acute.SideLimit
import SofaProof.Acute.PolyMirror
import SofaProof.Acute.P723Arms
import SofaProof.Acute.P723Arith

/-!
# Proposition 7.2.3 (the discrete inequality)

This file proves `Prop723` (stated in `SideLimit.lean`): for a polygon ω-cap `K ⊆ B(0, R)`
with angle set `Θ_n`, step `δ = ω/n`, and every `t ∈ Θ_n`,

  `σ_K({α(t)}) ≤ k_θ(g⁺(t)) δ + d_K(α(t))⁺ + C δ²`,

with `C` depending only on `θ` and `R` (for `δ ≤ min(1, sin θ / 2)`).

The proof follows the paper's proof of Proposition 7.2.3:

* `σ = τ + d ≤ τ + d⁺`, where `τ = τ_K(α(t))` is the niche side on the inner `α(t)`-line
  (Lemma 6.4.3(1), `tauθ_eq_tauHθ`);
* the side avoids both neighboring wedges; the neighbors `t ± δ` are mesh points, or the
  endpoints `0`, `ω`, whose wedges miss the fan, so both neighbors are available even at the
  first and last nodes. This gives the covering by three intervals (Lemma 7.2.1,
  `P723.tauH_al_le`);
* the lengths of the intervals are bounded through the arms (`P723.mu0_sub_muR_le`,
  `P723.mu0_sub_muL_le`, `P723.muSB_sub_muSA_le`);
* the arithmetic of Lemma 7.2.2(ii) (`P723.discrete_arith`) with `m = σ` and `e = d⁺`.

## Main statements

* `P723.edgeLength_al_le`: the inequality for one polygon cap, with explicit constants.
* `prop723 : Prop723`.
* `prop723Refl : Prop723Refl` and `prop732Sigma : Prop732Sigma` (the measure bounds of
  Proposition 7.3.2), through `PolyMirror.prop723Refl_of` and `prop732Sigma_of`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

namespace P723

/-- The constant of Proposition 7.2.3: `C = 1/s + 2/s² + 2(M + |τ|)/s² + 1` with
`M = 2R/s + R` the arm bound (Lemma 7.1.2), `s = sin θ`, `τ = tan(θ/2)`. -/
def constC (θ R : ℝ) : ℝ :=
  (1 / sin θ) + 2 * (1 / sin θ) ^ 2 +
    2 * ((2 * R / sin θ + R) + |tan (θ / 2)|) * (1 / sin θ) ^ 2 + 1

/-- The neighbors of a mesh point of `Θ_n` are mesh points or the endpoints `0`, `ω`. -/
theorem neighbors_mem {ω t : ℝ} {n : ℕ} (hn : 0 < n) (ht : t ∈ uniformAngles ω n) :
    (t - ω / n ∈ uniformAngles ω n ∨ t - ω / n = 0) ∧
      (t + ω / n ∈ uniformAngles ω n ∨ t + ω / n = ω) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hj
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · by_cases h1 : j = 1
    · subst h1; right; ring
    · left
      refine Finset.mem_image.2 ⟨j - 1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  · by_cases h1 : j + 1 = n
    · right
      have : (n : ℝ) = j + 1 := by exact_mod_cast h1.symm
      field_simp
      rw [this]
    · left
      refine Finset.mem_image.2 ⟨j + 1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      ring

/-- **Proposition 7.2.3** for one polygon cap, with explicit constants: if `δ = ω/n ≤ 1` and
`δ ≤ sin θ / 2`, then for every `t ∈ Θ_n`,
`σ_K({α(t)}) ≤ k_θ(g⁺(t)) δ + d_K(α(t))⁺ + C δ²` with `C = constC θ R`. -/
theorem edgeLength_al_le {θ ω R : ℝ} (hs : Setup θ ω) {n : ℕ} (hn : 1 < n) {K : Set ℝ²}
    (hK : IsPolyCapθ θ ω (uniformAngles ω n) K) (hR : ∀ p ∈ K, ‖p‖ ≤ R)
    (hδ1 : ω / n ≤ 1) (hδs : ω / n ≤ sin θ / 2) {t : ℝ} (ht : t ∈ uniformAngles ω n) :
    edgeLength K (al θ t) ≤ kθ θ (armGp θ K t) * (ω / n) +
      max (defectθ θ ω (uniformAngles ω n) K (al θ t)) 0 + constC θ R * (ω / n) ^ 2 := by
  set Θ := uniformAngles ω n with hΘ
  set δ := ω / n with hδdef
  have hP : PolySetupθ θ ω Θ := ⟨hs, uniformAngles_isAngleSet hs.ω_pos hn⟩
  have hn0 : 0 < n := by omega
  have hδ : 0 < δ := div_pos hs.ω_pos (by exact_mod_cast hn0)
  have hsθ := hs.sin_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  obtain ⟨hm, hp⟩ := neighbors_mem hn0 ht
  have hsd : 0 < sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [pi_gt_three])
  have hsdle : sin δ ≤ δ := Real.sin_le hδ.le
  have hsm : sin θ - δ ≤ sin (θ - δ) := by
    have := abs_sin_sub_sin_le θ (θ - δ)
    rw [show θ - (θ - δ) = δ by ring, abs_of_pos hδ] at this
    linarith [le_abs_self (sin θ - sin (θ - δ))]
  have hsp : sin θ - δ ≤ sin (θ + δ) := by
    have := abs_sin_sub_sin_le θ (θ + δ)
    rw [show θ - (θ + δ) = -δ by ring, abs_neg, abs_of_pos hδ] at this
    linarith [le_abs_self (sin θ - sin (θ + δ))]
  have hsp0 : 0 < sin (θ + δ) := by linarith
  have hsm0 : 0 < sin (θ - δ) := by linarith
  have hφ : al θ t ∈ diamondθFin θ ω Θ := al_mem_diamondθFin ht
  -- `σ ≤ τ + d⁺`
  have hσ : edgeLength K (al θ t) ≤ tauHθ θ ω Θ hP.nonempty (supportFn K) (al θ t) +
      max (defectθ θ ω Θ K (al θ t)) 0 := by
    have := le_max_left (defectθ θ ω Θ K (al θ t)) 0
    rw [defectθ, tauθ_eq_tauHθ hP hK hφ] at this ⊢
    linarith
  have hτ := tauH_al_le hP (supportFn K) ht hδ hm hp
  have hL := mu0_sub_muL_le (t := t) hKc hne hsθ hsd hsm0
  have hRw := mu0_sub_muR_le (t := t) hKc hne hsθ hsd hsp0
  have hS := muSB_sub_muSA_le (θ := θ) (t := t) hKc hne hsd
  have hgg : armGm θ K t ≤ armGp θ K t := by
    have := armGp_sub_armGm θ K t
    linarith [edgeLength_nonneg hKc hne (be t)]
  have hgM : |armGp θ K t - tan (θ / 2)| ≤ (2 * R / sin θ + R) + |tan (θ / 2)| :=
    (abs_sub _ _).trans (by linarith [abs_armGp_le hsθ hKc hne hR t])
  have hcd0 : 0 ≤ 1 - cos δ := by linarith [cos_le_one δ]
  have hcd : 1 - cos δ ≤ δ ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := δ)]
  have hW : 2 * ((1 - cos δ) / sin δ) ≤ δ + δ ^ 2 := by
    have := thalf_le_add_cube hδ hδ1
    have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
    linarith
  have := discrete_arith hsθ hδ hδ1 hδs hsd hsdle hcd0 hcd hW hsm hsp hgg hgM
    (le_max_right _ _) hσ hτ hL hRw hS
  exact this

end P723

/-- **Proposition 7.2.3** (discrete inequality). -/
theorem prop723 : Prop723 := by
  intro θ ω hs R
  have hsθ := hs.sin_pos
  set m := min 1 (sin θ / 2) with hmdef
  have hm0 : 0 < m := lt_min one_pos (by linarith)
  refine ⟨P723.constC θ R, ⌈ω / m⌉₊ + 1, ?_⟩
  intro n K hN hn hK hR t ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδm : ω / n ≤ m := by
    rw [div_le_iff₀ hn0]
    have h1 : ω / m ≤ n := by
      have := Nat.le_ceil (ω / m)
      have : (⌈ω / m⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈ω / m⌉₊ ≤ n by omega)
      linarith
    rw [div_le_iff₀ hm0] at h1
    linarith
  exact P723.edgeLength_al_le hs hn hK hR (hδm.trans (min_le_left _ _))
    (hδm.trans (min_le_right _ _)) ht

/-- **Proposition 7.2.3 for the reflection** (proof of Proposition 7.3.2). -/
theorem prop723Refl : Prop723Refl := PolyMirror.prop723Refl_of prop723

/-- **Proposition 7.3.2**, the measure bounds, unconditionally. -/
theorem prop732Sigma : Prop732Sigma := prop732Sigma_of prop723 prop723Refl

end AngledSofa.Acute
