import SofaProof.Obtuse.PatternI.S1959Lem1954
import SofaProof.Obtuse.PatternI.S1959Chord

/-!
# Lemma 19.5.4 (c)

`lem1954c_of` proves **Lemma 19.5.4 (c)** (admissibility at the cuts `r ≥ φ_F` on the
`α`-side and `r ≤ χ_G` on the `β`-side) from part (b), Lemma 19.1.1 (`Lem1911`) and
Corollary 19.5.3, following the printed proof:

* by (b) and (K6), `V_{L,1} ≤ X_β(r)_1 ≤ X_α(r)_1 ≤ V_{R,1}`, so both feet lie in `K`, and
  `V_R ∈ B_K`, `V_L ∈ D_K` give the floor contacts;
* the upper endpoint `p` of the chord `K ∩ Π_α` misses the niche (on the top line by
  Corollary 19.5.3, otherwise by Lemma 19.1.1), so part (a) puts it in `B_K`; the mirror
  argument gives the contact of `D_K` with `Π_β`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem cos_al (θ t : ℝ) : cos (al θ t) = sin (θ - t) := by
  unfold al; rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

theorem sin_al (θ t : ℝ) : sin (al θ t) = cos (θ - t) := by
  unfold al; rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

theorem cos_be (t : ℝ) : cos (be t) = -sin t := by unfold be; rw [cos_add_pi_div_two]

theorem sin_be (t : ℝ) : sin (be t) = cos t := by unfold be; rw [sin_add_pi_div_two]

theorem inner_u_al (θ t : ℝ) (z : ℝ²) :
    ⟪z, u (al θ t)⟫ = z 0 * sin (θ - t) + z 1 * cos (θ - t) := by
  rw [inner_eq]; simp only [u_coord_zero, u_coord_one, cos_al, sin_al]

theorem inner_u_be (t : ℝ) (z : ℝ²) : ⟪z, u (be t)⟫ = -(z 0 * sin t) + z 1 * cos t := by
  rw [inner_eq]; simp only [u_coord_zero, u_coord_one, cos_be, sin_be]; ring

/-- A point that is on the top line, or a boundary point strictly inside the strip, or `V_R`,
or `V_L`, misses the niche of a structured maximizer (Lemma 19.1.1 and Corollary 19.5.3). -/
theorem not_mem_niche_of_cases (hθ1 : π / 2 < θ) (hθπ : θ < π) (h11 : Lem1911 θ)
    (h53 : Cor1953 θ) (hK : IsStructuredMax θ K) {p : ℝ²}
    (hp : p 1 = 1 ∨ (0 < p 1 ∧ p 1 < 1 ∧ p ∈ frontier K) ∨ p = vRI K ∨ p = vLI K) :
    p ∉ nicheI θ K := by
  obtain ⟨hR, hL, hfr⟩ := h11 K hK.tight hK.regular
  have hq := h53 K hK.regular.isCap hK.regular.grounded hK.top
  rcases hp with h | ⟨h0, h1, hf⟩ | h | h
  · intro hN; have := niche_below_top hθ1 hθπ hq hN; linarith
  · exact hfr p hf h0 h1
  · rw [h]; exact hR
  · rw [h]; exact hL

theorem exists_top_point (hK : IsCapI θ K) : ∃ T ∈ K, T 1 = 1 := by
  obtain ⟨T, hT, h⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (π / 2)
  refine ⟨T, hT, ?_⟩
  rw [inner_u_pi_div_two, hK.supp_top] at h
  exact h

/-- **Lemma 19.5.4 (c)** from (b), Lemma 19.1.1 and Corollary 19.5.3. -/
theorem lem1954c_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h11 : Lem1911 θ) (h54b : Lem1954b θ)
    (h53 : Cor1953 θ) : Lem1954c θ := by
  intro K hK φF χG hZ
  have hC := hK.regular.isCap
  have hKc := hC.isCompact
  have hKne := hC.nonempty
  have hg := hK.regular.grounded
  have hV := h54b K hK
  obtain ⟨T, hT, hT1⟩ := exists_top_point hC
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hsn := sin_ne_zero_of_obtuse hθ1 hθπ
  have hcn := one_add_cos_ne_zero_of_obtuse hθ1 hθπ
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
  constructor
  · -- the `α`-side
    intro r hFr hr0 hrθ
    obtain ⟨hsr, hsθr, hh, hA, hB, hA0, hB0⟩ := hdata r hr0 hrθ
    set q := innerC θ K r with hq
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
    have hXK : footAl θ K r ∈ K := floor_mem_of_between hKc hC.convex hg hX1 hXL hXR
    refine ⟨hXK, ?_, ⟨vRI K, ⟨vRI_mem hKc hg, ?_⟩, vRI_one K⟩⟩
    · have hfc : ⟪footAl θ K r, u (al θ r)⟫ = supportFn K (al θ r) - 1 := by
        unfold footAl
        rw [inner_sub_left, inner_smul_left, inner_v_u, inner_innerC_u_al hsn hcn]; simp
      obtain ⟨p, hpK, hpc, hcase, -⟩ := exists_chord_top hKc hC.convex hg hC.subset hT hT1
        (inner_v_u (al θ r)) (by rw [v_coord_one, cos_al]; exact hsθr) hXK hfc
      have hpN := not_mem_niche_of_cases hθ1 hθπ h11 h53 hK hcase
      have hAp : wallAz θ K p r = 0 := by rw [wallAz_eq hθ1 hθπ, hpc]; ring
      have hall := lem1954a_al hθ1 hθπ hKc hKne hpN hr0.le
        (fun t ht => hZ.armF_nonneg ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1]))
        hAp.ge
      refine ⟨p, ⟨hpK, mem_iInter₂.2 fun t ht => ?_⟩, hAp⟩
      show supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫
      have := hall t ht
      rw [wallAz_eq hθ1 hθπ] at this
      linarith
    · refine mem_iInter₂.2 fun t ht => ?_
      show supportFn K (al θ t) - 1 ≤ ⟪vRI K, u (al θ t)⟫
      have := (hV t ⟨by linarith [ht.1], ht.2⟩).1
      rw [wallAz_eq hθ1 hθπ] at this
      linarith
  · -- the `β`-side
    intro r hGr hr0 hrθ
    obtain ⟨hsr, hsθr, hh, hA, hB, hA0, hB0⟩ := hdata r hr0 hrθ
    set q := innerC θ K r with hq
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
    have hYK : footBe θ K r ∈ K := floor_mem_of_between hKc hC.convex hg hY1 hYL hYR
    refine ⟨hYK, ?_, ⟨vLI K, ⟨vLI_mem hKc hg, ?_⟩, vLI_one K⟩⟩
    · have hfc : ⟪footBe θ K r, u (be r)⟫ = supportFn K (be r) - 1 := by
        unfold footBe
        rw [inner_add_left, inner_smul_left, inner_v_u, inner_innerC_u_be hsn hcn]; simp
      have hdn : ⟪-v (be r), u (be r)⟫ = 0 := by rw [inner_neg_left, inner_v_u, neg_zero]
      obtain ⟨p, hpK, hpc, hcase, -⟩ := exists_chord_top hKc hC.convex hg hC.subset hT hT1
        hdn (by rw [PiLp.neg_apply, v_coord_one, cos_be]; simpa using hsr) hYK hfc
      have hpN := not_mem_niche_of_cases hθ1 hθπ h11 h53 hK hcase
      have hBp : wallBz θ K p r = 0 := by rw [wallBz_eq hθ1 hθπ, hpc]; ring
      have hall := lem1954a_be hθ1 hθπ hKc hKne hpN hrθ.le
        (fun t ht => hZ.armG_nonneg ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]))
        hBp.ge
      refine ⟨p, ⟨hpK, mem_iInter₂.2 fun t ht => ?_⟩, hBp⟩
      show supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫
      have := hall t ht
      rw [wallBz_eq hθ1 hθπ] at this
      linarith
    · refine mem_iInter₂.2 fun t ht => ?_
      show supportFn K (be t) - 1 ≤ ⟪vLI K, u (be t)⟫
      have := (hV t ⟨ht.1, by linarith [ht.2]⟩).2
      rw [wallBz_eq hθ1 hθπ] at this
      linarith

end AngledSofa.Obtuse.PatternI
