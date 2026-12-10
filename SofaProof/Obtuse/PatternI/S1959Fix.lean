import SofaProof.Obtuse.PatternI.S1959Lem1954c

/-!
# The fixed-cut step of Proposition 19.5.9

`step1959Fix_of` proves `Step1959Fix θ φ` ("admissibility at the fixed cuts" in the proof of
**Proposition 19.5.9**) from Lemma 19.5.4 (b), Lemma 19.1.1, the contact step
`ContactV1954`, Corollary 19.5.3, and the named step `ChordE1959`: the point
`E = V_R − u_α(φ)` of the cut line at height `h₀ = −cos(θ − φ)` lies in `K` when `h₀ > 0`
(the paragraphs "A chord on the left" and "A chord on the right" of the paper), and its
mirror. Following the paper: the upper end `p = E + κ₀ v_α(φ)` of the chord `K ∩ Π_α` has
`κ₀ ≥ 0`, so (19.15) `A_p(t) = 1 − cos(t − φ) + κ₀ sin(t − φ) ≥ 0` on `[φ, φ_F]`; `p` misses
the niche, and Lemma 19.5.4 (a) continues `A_p ≥ 0` to `[φ_F, θ]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ φ : ℝ} {K : Set ℝ²}

/-- The two chords of the fixed-cut step of **Proposition 19.5.9**: at `φ = φ_G`, if
`φ < φ_F` and `h₀ = −cos(θ − φ) > 0`, then `E = V_R − u_α(φ)` lies in `K`; and if
`θ − φ > χ_G` and `h₀ > 0`, then `V_L − u_β(θ − φ)` lies in `K`. -/
def ChordE1959 (θ φ : ℝ) : Prop :=
  PhiGFacts1959 θ φ → ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    (φ < φF → 0 < -cos (θ - φ) → vRI K - u (al θ φ) ∈ K) ∧
      (χG < θ - φ → 0 < -cos (θ - φ) → vLI K - u (be (θ - φ)) ∈ K)

theorem inner_u_self59 (t : ℝ) : ⟪u t, u t⟫ = 1 := by
  rw [inner_eq]; simp only [u_coord_zero, u_coord_one]; nlinarith [cos_sq_add_sin_sq t]

theorem coord_one_eq (a : ℝ) (y : ℝ²) : y 1 = sin a * ⟪y, u a⟫ + cos a * ⟪y, v a⟫ := by
  rw [inner_eq, inner_eq]; simp only [u_coord_zero, u_coord_one, v_coord_zero, v_coord_one]
  linear_combination (-(y 1)) * cos_sq_add_sin_sq a

/-- The feet of a structured maximizer lie in `K` (from Lemma 19.5.4 (b) and (K6)). -/
theorem feet_mem (hθ1 : π / 2 < θ) (hθπ : θ < π) (h54b : Lem1954b θ)
    (hK : IsStructuredMax θ K) {r : ℝ} (hr0 : 0 < r) (hrθ : r < θ) :
    footAl θ K r ∈ K ∧ footBe θ K r ∈ K := by
  have hC := hK.regular.isCap
  have hKc := hC.isCompact
  have hg := hK.regular.grounded
  have hV := h54b K hK
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hsin : ∀ r, sin θ = sin r * cos (θ - r) + cos r * sin (θ - r) := by
    intro r; have := sin_add r (θ - r); rwa [add_sub_cancel] at this
  -- data at a cut `r ∈ (0, θ)`
  have hdata : ∀ r, 0 < r → r < θ →
      0 < sin r ∧ 0 < sin (θ - r) ∧ 0 ≤ cornerH θ K r ∧
      wallAz θ K (vRI K) r = (vRI K 0 - innerC θ K r 0) * sin (θ - r) -
        cornerH θ K r * cos (θ - r) ∧
      wallBz θ K (vLI K) r = -((vLI K 0 - innerC θ K r 0) * sin r) -
        cornerH θ K r * cos r ∧
      0 ≤ wallAz θ K (vRI K) r ∧ 0 ≤ wallBz θ K (vLI K) r := by
    intro r hr0 hrθ
    refine ⟨sin_pos_of_pos_of_lt_pi hr0 (by linarith), sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith), hK.floor r ⟨hr0.le, hrθ.le⟩, ?_, ?_, (hV r ⟨hr0.le, hrθ.le⟩).1,
      (hV r ⟨hr0.le, hrθ.le⟩).2⟩
    · unfold wallAz cornerH; rw [inner_u_al]; simp only [PiLp.sub_apply, vRI_one]; ring
    · unfold wallBz cornerH; rw [inner_u_be]; simp only [PiLp.sub_apply, vLI_one]; ring
  obtain ⟨hsr, hsθr, hh, hA, hB, hA0, hB0⟩ := hdata r hr0 hrθ
  constructor
  · set q := innerC θ K r with hq
    set h := cornerH θ K r with hhdef
    have hX0 : footAl θ K r 0 = q 0 + h / sin (θ - r) * cos (θ - r) := by
      simp only [footAl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_zero, sin_al]
      ring
    have hX1 : footAl θ K r 1 = 0 := by
      simp only [footAl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_al]
      unfold cornerH; field_simp; ring
    have hXR : footAl θ K r 0 ≤ vRI K 0 := by
      rw [hX0]
      have : h / sin (θ - r) * cos (θ - r) * sin (θ - r) = h * cos (θ - r) := by
        field_simp
      nlinarith
    have hXL : vLI K 0 ≤ footAl θ K r 0 := by
      rw [hX0]
      have e1 : h / sin (θ - r) * cos (θ - r) * sin (θ - r) = h * cos (θ - r) := by
        field_simp
      have key : 0 ≤ (q 0 + h / sin (θ - r) * cos (θ - r) - vLI K 0) * (sin r * sin (θ - r)) := by
        have : (q 0 + h / sin (θ - r) * cos (θ - r) - vLI K 0) * (sin r * sin (θ - r)) =
            sin (θ - r) * wallBz θ K (vLI K) r + h * sin θ := by
          rw [hB, hsin r]
          have e2 : h / sin (θ - r) * cos (θ - r) * (sin r * sin (θ - r)) =
              h * cos (θ - r) * sin r := by field_simp
          linear_combination e2
        rw [this]
        exact add_nonneg (mul_nonneg hsθr.le hB0) (mul_nonneg hh hs.le)
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hsr hsθr]
    exact floor_mem_of_between hKc hC.convex hg hX1 hXL hXR
  · set q := innerC θ K r with hq
    set h := cornerH θ K r with hhdef
    have hY0 : footBe θ K r 0 = q 0 - h / sin r * cos r := by
      simp only [footBe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_zero, sin_be]
      ring
    have hY1 : footBe θ K r 1 = 0 := by
      simp only [footBe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_be]
      unfold cornerH; field_simp; ring
    have hYL : vLI K 0 ≤ footBe θ K r 0 := by
      rw [hY0]
      have : h / sin r * cos r * sin r = h * cos r := by field_simp
      nlinarith
    have hYR : footBe θ K r 0 ≤ vRI K 0 := by
      rw [hY0]
      have key : 0 ≤ (vRI K 0 - (q 0 - h / sin r * cos r)) * (sin r * sin (θ - r)) := by
        have : (vRI K 0 - (q 0 - h / sin r * cos r)) * (sin r * sin (θ - r)) =
            sin r * wallAz θ K (vRI K) r + h * sin θ := by
          rw [hA, hsin r]
          have e2 : h / sin r * cos r * (sin r * sin (θ - r)) = h * cos r * sin (θ - r) := by
            field_simp
          linear_combination e2
        rw [this]
        exact add_nonneg (mul_nonneg hsr.le hA0) (mul_nonneg hh hs.le)
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hsr hsθr]
    exact floor_mem_of_between hKc hC.convex hg hY1 hYL hYR

/-- **The fixed-cut step of Proposition 19.5.9** from Lemma 19.5.4 (b), Lemma 19.1.1, the
contact step, Corollary 19.5.3 and the two chords. -/
theorem step1959Fix_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h11 : Lem1911 θ)
    (hCV : ContactV1954 θ) (h54b : Lem1954b θ) (h53 : Cor1953 θ) (hE : ChordE1959 θ φ) :
    Step1959Fix θ φ := by
  intro hφ K hK φF χG hZ
  obtain ⟨hφ0, hφm, -, -, -⟩ := id hφ
  have hC := hK.regular.isCap
  have hKc := hC.isCompact
  have hKne := hC.nonempty
  have hg := hK.regular.grounded
  have hV := h54b K hK
  obtain ⟨T, hT, hT1⟩ := exists_top_point hC
  have hsn := sin_ne_zero_of_obtuse hθ1 hθπ
  have hcn := one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  obtain ⟨hcR, hcL⟩ := hCV K hK φF χG hZ
  obtain ⟨hER, hEL⟩ := hE hφ K hK φF χG hZ
  have hsφ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · -- the `α`-side at `φ < φ_F`
    intro hφF
    have hφFθ : φF ≤ θ / 2 := hZ.1
    have hfeet := feet_mem hθ1 hθπ h54b hK hφ0 (by linarith)
    refine ⟨hfeet.1, ?_, ⟨vRI K, ⟨vRI_mem hKc hg, mem_iInter₂.2 fun t ht => ?_⟩, vRI_one K⟩⟩
    · have hfc : ⟪footAl θ K φ, u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
        unfold footAl
        rw [inner_sub_left, inner_smul_left, inner_v_u, inner_innerC_u_al hsn hcn]; simp
      obtain ⟨p, hpK, hpc, hcase, hpmax⟩ := exists_chord_top hKc hC.convex hg hC.subset hT hT1
        (inner_v_u (al θ φ)) (by rw [v_coord_one, cos_al]; exact hsφ) hfeet.1 hfc
      have hpN := not_mem_niche_of_cases hθ1 hθπ h11 h53 hK hcase
      have hcφ := hcR φ ⟨hφ0.le, le_max_of_le_left hφF.le⟩
      -- the height of `p`
      have hp2 : -cos (θ - φ) ≤ p 1 := by
        by_cases h0 : 0 < -cos (θ - φ)
        · have hEK := hER hφF h0
          have hEc : ⟪vRI K - u (al θ φ), u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
            rw [inner_sub_left, inner_u_self59, hcφ]
          have := hpmax _ hEK hEc
          simpa [sin_al] using this
        · push Not at h0
          linarith [(hC.subset hpK).1]
      set w := p - vRI K with hw
      have hwu : ⟪w, u (al θ φ)⟫ = -1 := by
        rw [hw, inner_sub_left, hpc, hcφ]; ring
      have hw1 := coord_one_eq (al θ φ) w
      rw [hwu, sin_al, cos_al] at hw1
      have hw1' : w 1 = p 1 := by simp [hw]
      have hκ : 0 ≤ ⟪w, v (al θ φ)⟫ := by
        by_contra h; push Not at h; nlinarith
      have hA1 : ∀ t ∈ Icc φ φF, 0 ≤ wallAz θ K p t := by
        intro t ht
        have hct := hcR t ⟨by linarith [ht.1], le_max_of_le_left ht.2⟩
        have hal : al θ t = al θ φ + (t - φ) := by unfold al; ring
        rw [wallAz_eq hθ1 hθπ, ← hct]
        have : ⟪p, u (al θ t)⟫ - ⟪vRI K, u (al θ t)⟫ + 1 =
            1 - cos (t - φ) + sin (t - φ) * ⟪w, v (al θ φ)⟫ := by
          rw [← inner_sub_left, ← hw, hal, u_add59, inner_add_right, inner_smul_right,
            inner_smul_right, hwu]; ring
        rw [this]
        have h1 := cos_le_one (t - φ)
        have h2 : 0 ≤ sin (t - φ) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
        nlinarith [mul_nonneg h2 hκ]
      have hA2 := lem1954a_al hθ1 hθπ hKc hKne hpN (r := φF) (by linarith)
        (fun t ht => hZ.armF_nonneg ⟨by linarith [ht.1], ht.2⟩ ht.1)
        (hA1 φF ⟨hφF.le, le_rfl⟩)
      refine ⟨p, ⟨hpK, mem_iInter₂.2 fun t ht => ?_⟩, ?_⟩
      · show supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫
        have : 0 ≤ wallAz θ K p t := by
          rcases le_total t φF with h | h
          · exact hA1 t ⟨ht.1, h⟩
          · exact hA2 t ⟨h, ht.2⟩
        rw [wallAz_eq hθ1 hθπ] at this
        linarith
      · rw [wallAz_eq hθ1 hθπ, hpc]; ring
    · show supportFn K (al θ t) - 1 ≤ ⟪vRI K, u (al θ t)⟫
      have := (hV t ⟨by linarith [ht.1], ht.2⟩).1
      rw [wallAz_eq hθ1 hθπ] at this
      linarith
  · -- the `β`-side at `θ − φ > χ_G`
    intro hχG
    have hχθ : θ / 2 ≤ χG := hZ.2.1
    set χ := θ - φ with hχ
    have hsχ : 0 < sin χ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hfeet := feet_mem hθ1 hθπ h54b hK (r := χ) (by linarith) (by linarith)
    refine ⟨hfeet.2, ?_, ⟨vLI K, ⟨vLI_mem hKc hg, mem_iInter₂.2 fun t ht => ?_⟩, vLI_one K⟩⟩
    · have hfc : ⟪footBe θ K χ, u (be χ)⟫ = supportFn K (be χ) - 1 := by
        unfold footBe
        rw [inner_add_left, inner_smul_left, inner_v_u, inner_innerC_u_be hsn hcn]; simp
      have hdn : ⟪-v (be χ), u (be χ)⟫ = 0 := by rw [inner_neg_left, inner_v_u, neg_zero]
      obtain ⟨p, hpK, hpc, hcase, hpmax⟩ := exists_chord_top hKc hC.convex hg hC.subset hT hT1
        hdn (by rw [PiLp.neg_apply, v_coord_one, cos_be]; simpa using hsχ) hfeet.2 hfc
      have hpN := not_mem_niche_of_cases hθ1 hθπ h11 h53 hK hcase
      have hcχ := hcL χ ⟨min_le_of_left_le hχG.le, by linarith⟩
      have hp2 : -cos χ ≤ p 1 := by
        by_cases h0 : 0 < -cos χ
        · have hEK := hEL hχG h0
          have hEc : ⟪vLI K - u (be χ), u (be χ)⟫ = supportFn K (be χ) - 1 := by
            rw [inner_sub_left, inner_u_self59, hcχ]
          have := hpmax _ hEK hEc
          simpa [sin_be] using this
        · push Not at h0
          linarith [(hC.subset hpK).1]
      set w := p - vLI K with hw
      have hwu : ⟪w, u (be χ)⟫ = -1 := by
        rw [hw, inner_sub_left, hpc, hcχ]; ring
      have hw1 := coord_one_eq (be χ) w
      rw [hwu, sin_be, cos_be] at hw1
      have hw1' : w 1 = p 1 := by simp [hw]
      have hκ : ⟪w, v (be χ)⟫ ≤ 0 := by
        by_contra h; push Not at h; nlinarith
      have hB1 : ∀ t ∈ Icc χG χ, 0 ≤ wallBz θ K p t := by
        intro t ht
        have hct := hcL t ⟨min_le_of_left_le ht.1, by linarith [ht.2]⟩
        have hbe : be t = be χ + (t - χ) := by unfold be; ring
        rw [wallBz_eq hθ1 hθπ, ← hct]
        have : ⟪p, u (be t)⟫ - ⟪vLI K, u (be t)⟫ + 1 =
            1 - cos (t - χ) + sin (t - χ) * ⟪w, v (be χ)⟫ := by
          rw [← inner_sub_left, ← hw, hbe, u_add59, inner_add_right, inner_smul_right,
            inner_smul_right, hwu]; ring
        rw [this]
        have h1 := cos_le_one (t - χ)
        have h2 : sin (t - χ) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h2 hκ]
      have hB2 := lem1954a_be hθ1 hθπ hKc hKne hpN (r := χG) (by linarith)
        (fun t ht => hZ.armG_nonneg ⟨ht.1, by linarith [ht.2]⟩ ht.2)
        (hB1 χG ⟨le_rfl, hχG.le⟩)
      refine ⟨p, ⟨hpK, mem_iInter₂.2 fun t ht => ?_⟩, ?_⟩
      · show supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫
        have : 0 ≤ wallBz θ K p t := by
          rcases le_total t χG with h | h
          · exact hB2 t ⟨ht.1, h⟩
          · exact hB1 t ⟨h, ht.2⟩
        rw [wallBz_eq hθ1 hθπ] at this
        linarith
      · rw [wallBz_eq hθ1 hθπ, hpc]; ring
    · show supportFn K (be t) - 1 ≤ ⟪vLI K, u (be t)⟫
      have := (hV t ⟨ht.1, by linarith [ht.2]⟩).2
      rw [wallBz_eq hθ1 hθπ] at this
      linarith

end AngledSofa.Obtuse.PatternI
