import SofaProof.Paper.Ch16_L1631Cut

/-!
# Lemma 16.3.1, second statement: the Gerver range accumulates at a crossing

`lemma_16_3_1_cut` gives the derivative of the arm gap along the moving Gerver cut within the
Gerver range `GRange L`. A within-derivative carries no information at an isolated point, so this
file shows that the crossing angle `θ₀` is an accumulation point of `GRange L`:

* an inner cut (`d₀ < L`) makes `GRange L` a neighborhood of `θ₀` in `[π/2, θ₂]`
  (`GRange_mem_nhdsWithin`);
* a full cut (`d₀ = L`): the cut residual at `d = L` has `θ`-derivative `2Φ_θ − 1 = −ℓ` and the
  residual at `d = 0` stays negative, so by the intermediate value theorem the cut exists on the
  left of `θ₀` when `ℓ > 0` (`GRange_eventually_left`) and on the right when `ℓ < 0`
  (`GRange_eventually_right`).

`lemma_16_3_1_cut_full` combines these with `lemma_16_3_1_cut`. The remaining cases (`d₀ = L`
with `ℓ = 0`, or with the favorable side cut off by an endpoint of `[π/2, θ₂]`) are stated as
exclusions: the paper does not determine the sign of `ℓ`.
-/

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.ObtuseFive

variable {L : ℝ}

/-- A function vanishing at `x` with negative derivative there is positive just to the left. -/
theorem acc_pos_left {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : f x = 0)
    (hneg : f' < 0) : ∀ᶠ t in 𝓝[<] x, 0 < f t := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (gt_mem_nhds hneg)
  have ht' : ∀ᶠ t in 𝓝[<] x, slope f x t < 0 :=
    nhdsWithin_mono _ (fun t (h : t < x) => ne_of_lt h) ht
  filter_upwards [ht', self_mem_nhdsWithin] with t h1 (h2 : t < x)
  rw [slope_def_field, hx, sub_zero] at h1
  have h3 : t - x < 0 := by linarith
  exact (div_neg_iff.mp h1).elim (fun h => h.1) (fun h => absurd h3 (not_lt.mpr h.2.le))

/-- A function vanishing at `x` with positive derivative there is positive just to the right. -/
theorem acc_pos_right {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : f x = 0)
    (hpos : 0 < f') : ∀ᶠ t in 𝓝[>] x, 0 < f t := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (lt_mem_nhds hpos)
  have ht' : ∀ᶠ t in 𝓝[>] x, 0 < slope f x t :=
    nhdsWithin_mono _ (fun t (h : x < t) => ne_of_gt h) ht
  filter_upwards [ht', self_mem_nhdsWithin] with t h1 (h2 : x < t)
  rw [slope_def_field, hx, sub_zero] at h1
  have h3 : 0 < t - x := by linarith
  exact (div_pos_iff.mp h1).elim (fun h => h.1) (fun h => absurd h3 (not_lt.mpr h.2.le))

section Boundary

variable (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
include hL0 hL

/-- The cut residual at the full length `d = L` has `θ`-derivative `2Φ_θ − 1 = −ℓ`. -/
theorem hasDerivAt_cutRes_L {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    HasDerivAt (fun t => cutRes L (t, L)) (2 * deriv (PhT L L) θ - 1) θ := by
  have hP := (phase_theta hθ hL0 hL ⟨hL0.le, le_rfl⟩).1
  have h := (((hasDerivAt_const θ L).add (hP.const_mul 2)).add_const L).sub (hasDerivAt_id θ)
  simp only [zero_add] at h
  exact h

/-- Every angle near `θ₀` at which the residual at `d = L` is positive and the residual at
`d = 0` is negative lies in the Gerver range. -/
theorem mem_GRange_of_signs {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (h0 : cutRes L (θ, 0) < 0)
    (hLp : 0 < cutRes L (θ, L)) : θ ∈ GRange L := by
  refine ⟨hθ, ?_⟩
  obtain ⟨d, hd, hd0⟩ :=
    intermediate_value_Icc hL0.le (continuousOn_cutRes_snd hL0 hL hθ) ⟨h0.le, hLp.le⟩
  exact ⟨d, hd, hd0⟩

theorem cutRes_zero_neg {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L) : cutRes L (θ₀, 0) < 0 := by
  obtain ⟨hd₀, hz₀⟩ := gcut_spec hθ₀
  have hpos := (cut_facts hL0 hL hθ₀).2
  have := cutRes_strictMono hL0 hL hθ₀.1 ⟨le_rfl, hL0.le⟩ hd₀ hpos
  simp only at this; rwa [hz₀] at this

/-- **Boundary cut, left side.** If the cut at `θ₀` is the full arm (`d₀ = L`) and
`ℓ = 1 − 2Φ_θ > 0` at `(θ₀, L)`, then every angle just to the left of `θ₀` lies in the
Gerver range (provided `θ₀ > π/2`). -/
theorem GRange_eventually_left {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L) (hfull : gcut L θ₀ = L)
    (hℓ : 0 < 1 - 2 * deriv (PhT L L) θ₀) (hlo : π / 2 < θ₀) :
    ∀ᶠ θ in 𝓝[<] θ₀, θ ∈ GRange L := by
  have hz : cutRes L (θ₀, L) = 0 := by have := (gcut_spec hθ₀).2; rwa [hfull] at this
  have hpos := acc_pos_left (hasDerivAt_cutRes_L hL0 hL hθ₀.1) hz (by linarith)
  have e1 := (continuousAt_cutRes_fst hL0 hL hθ₀.1 ⟨le_rfl, hL0.le⟩).eventually
    (gt_mem_nhds (cutRes_zero_neg hL0 hL hθ₀))
  filter_upwards [hpos, nhdsWithin_le_nhds e1, Ioo_mem_nhdsLT hlo] with θ h1 h2 h3
  exact mem_GRange_of_signs hL0 hL ⟨h3.1.le, h3.2.le.trans hθ₀.1.2⟩ h2 h1

/-- **Boundary cut, right side.** If the cut at `θ₀` is the full arm (`d₀ = L`) and
`ℓ = 1 − 2Φ_θ < 0` at `(θ₀, L)`, then every angle just to the right of `θ₀` lies in the
Gerver range (provided `θ₀ < θ₂`). -/
theorem GRange_eventually_right {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L) (hfull : gcut L θ₀ = L)
    (hℓ : 1 - 2 * deriv (PhT L L) θ₀ < 0) (hhi : θ₀ < θ₂) :
    ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ GRange L := by
  have hz : cutRes L (θ₀, L) = 0 := by have := (gcut_spec hθ₀).2; rwa [hfull] at this
  have hpos := acc_pos_right (hasDerivAt_cutRes_L hL0 hL hθ₀.1) hz (by linarith)
  have e1 := (continuousAt_cutRes_fst hL0 hL hθ₀.1 ⟨le_rfl, hL0.le⟩).eventually
    (gt_mem_nhds (cutRes_zero_neg hL0 hL hθ₀))
  filter_upwards [hpos, nhdsWithin_le_nhds e1, Ioo_mem_nhdsGT hhi] with θ h1 h2 h3
  exact mem_GRange_of_signs hL0 hL ⟨hθ₀.1.1.trans h3.1.le, h3.2.le⟩ h2 h1

/-- **The Gerver range accumulates at `θ₀`** in each nondegenerate case: an inner cut
(`d₀ < L`), or a full cut (`d₀ = L`) with `ℓ = 1 − 2Φ_θ > 0` and `θ₀ > π/2`, or with `ℓ < 0` and
`θ₀ < θ₂`. -/
theorem GRange_accPt {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L)
    (hnd : gcut L θ₀ < L ∨ (gcut L θ₀ = L ∧ 0 < 1 - 2 * deriv (PhT L L) θ₀ ∧ π / 2 < θ₀) ∨
      (gcut L θ₀ = L ∧ 1 - 2 * deriv (PhT L L) θ₀ < 0 ∧ θ₀ < θ₂)) :
    AccPt θ₀ (𝓟 (GRange L)) := by
  rw [accPt_iff_frequently_nhdsNE]
  have hlt : 𝓝[<] θ₀ ≤ 𝓝[≠] θ₀ := nhdsWithin_mono _ (fun t (h : t < θ₀) => ne_of_lt h)
  have hgt : 𝓝[>] θ₀ ≤ 𝓝[≠] θ₀ := nhdsWithin_mono _ (fun t (h : θ₀ < t) => ne_of_gt h)
  rcases hnd with hin | ⟨hf, hℓ, hlo⟩ | ⟨hf, hℓ, hhi⟩
  · have hN := GRange_mem_nhdsWithin hL0 hL hθ₀ hin
    rcases lt_or_eq_of_le hθ₀.1.2 with hhi | heq
    · have hI : Icc (π / 2) θ₂ ∈ 𝓝[>] θ₀ :=
        mem_of_superset (Ioo_mem_nhdsGT hhi) (fun t ht => ⟨hθ₀.1.1.trans ht.1.le, ht.2.le⟩)
      have h : ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ GRange L := nhdsWithin_le_of_mem hI hN
      exact h.frequently.filter_mono hgt
    · have hlo : π / 2 < θ₀ := heq ▸ pi_div_two_lt_θ₂'
      have hI : Icc (π / 2) θ₂ ∈ 𝓝[<] θ₀ := Icc_mem_nhdsLT_of_mem ⟨hlo, hθ₀.1.2⟩
      have h : ∀ᶠ θ in 𝓝[<] θ₀, θ ∈ GRange L := nhdsWithin_le_of_mem hI hN
      exact h.frequently.filter_mono hlt
  · exact (GRange_eventually_left hL0 hL hθ₀ hf hℓ hlo).frequently.filter_mono hlt
  · exact (GRange_eventually_right hL0 hL hθ₀ hf hℓ hhi).frequently.filter_mono hgt

end Boundary

/-- **Lemma 16.3.1 (Crossing of the arm gap), second statement, with the accumulation of the
Gerver range.** Fix `0 < L ≤ H_max = θ₂/2` and an angle `θ₀` of the Gerver range at which the
gap `𝒟 = V − X(d)` vanishes on the cut `d₀ = d(θ₀)`. Then:

1. (`lemma_16_3_1_cut`) `θ ↦ 𝒟(θ, d(θ))` has a positive derivative `D'` at `θ₀` within the
   Gerver range, equal to the chain-rule value `𝒟_θ + 𝒟_d · (1 − 2Φ_θ)/(1 + 2Φ_d)`, and an inner
   cut (`d₀ < L`) makes the Gerver range a neighborhood of `θ₀` within `[π/2, θ₂]`;
2. a full cut (`d₀ = L`) with `ℓ = 1 − 2Φ_θ(θ₀, L) > 0` and `θ₀ > π/2` puts every angle just
   left of `θ₀` in the Gerver range; with `ℓ < 0` and `θ₀ < θ₂`, every angle just right of `θ₀`;
3. in each of these nondegenerate cases `θ₀` is an accumulation point of the Gerver range, so
   the within-derivative `D'` is unique (`θ₀` is not isolated).

Not covered: a full cut with `ℓ = 0`, or with `ℓ > 0` at `θ₀ = π/2`, or with `ℓ < 0` at
`θ₀ = θ₂`. The paper does not determine the sign of `ℓ` (it uses only `max(0, ℓ)`), and in those
cases `θ₀` may be an isolated point of the Gerver range. -/
theorem lemma_16_3_1_cut_full (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L)
    (hz : gapQ L (θ₀, gcut L θ₀) = 0) :
    ∃ D' : ℝ, 0 < D' ∧ HasDerivWithinAt (fun θ => gapQ L (θ, gcut L θ)) D' (GRange L) θ₀ ∧
      (∃ Dθ Dd Φθ Φd : ℝ, HasDerivAt (fun θ => gapQ L (θ, gcut L θ₀)) Dθ θ₀ ∧
        HasDerivAt (fun d => gapQ L (θ₀, d)) Dd (gcut L θ₀) ∧
        HasDerivAt (PhT L (gcut L θ₀)) Φθ θ₀ ∧
        HasDerivAt (fun d => PhT L d θ₀) Φd (gcut L θ₀) ∧
        0 < 1 + 2 * Φd ∧ D' = Dθ + Dd * ((1 - 2 * Φθ) / (1 + 2 * Φd))) ∧
      (gcut L θ₀ < L → GRange L ∈ 𝓝[Icc (π / 2) θ₂] θ₀) ∧
      (gcut L θ₀ = L → 0 < 1 - 2 * deriv (PhT L L) θ₀ → π / 2 < θ₀ →
        ∀ᶠ θ in 𝓝[<] θ₀, θ ∈ GRange L) ∧
      (gcut L θ₀ = L → 1 - 2 * deriv (PhT L L) θ₀ < 0 → θ₀ < θ₂ →
        ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ GRange L) ∧
      ((gcut L θ₀ < L ∨ (gcut L θ₀ = L ∧ 0 < 1 - 2 * deriv (PhT L L) θ₀ ∧ π / 2 < θ₀) ∨
          (gcut L θ₀ = L ∧ 1 - 2 * deriv (PhT L L) θ₀ < 0 ∧ θ₀ < θ₂)) →
        AccPt θ₀ (𝓟 (GRange L)) ∧
        ∀ D'' : ℝ, HasDerivWithinAt (fun θ => gapQ L (θ, gcut L θ)) D'' (GRange L) θ₀ →
          D'' = D') := by
  obtain ⟨D', hD', hder, hchain, hin⟩ := lemma_16_3_1_cut hL0 hL hθ₀ hz
  refine ⟨D', hD', hder, hchain, hin, fun hf hℓ hlo => GRange_eventually_left hL0 hL hθ₀ hf hℓ hlo,
    fun hf hℓ hhi => GRange_eventually_right hL0 hL hθ₀ hf hℓ hhi, fun hnd => ?_⟩
  have hacc := GRange_accPt hL0 hL hθ₀ hnd
  exact ⟨hacc, fun D'' h => (hacc.uniqueDiffWithinAt.eq_deriv _ h hder)⟩

end AngledSofa.Paper.L1631G
