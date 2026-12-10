import SofaProof.Acute.Triples

/-!
# Theorem 9.5.4: `A(K) ≤ Q_θ(K, B_K, D_K)`

Standing conventions of Chapter 9: `0 < θ ≤ π/2`, `0 < φ < θ/2`, `χ = θ − φ`. The two tail
half-planes are `H̆^R = H^b_K(φ)` and `H̆^L = H^d_K(χ)`, with boundary lines `b^R_K`, `d^L_K`
meeting the floor at `W^R_K` and `Z^L_K` (Section 9.4).

* `WR`, `ZL`: the floor points `W^R_K`, `Z^L_K`, with abscissae `(a(φ) − 1)/sin χ` and
  `−(b(χ) − 1)/sin χ` (Section 9.4).
* `segJ_cycle_eq_zero`: three points on one line have `J(p, q) + J(q, r) + J(r, p) = 0`
  (the collinear case of Lemma 9.2.1).
* `inter_hpB_hpD_eq_empty`: **Lemma 9.4.3** (first claim) (the tail half-planes are disjoint inside `P`).
* `Lemma952R`, `Lemma952L`: **Lemma 9.5.2** (tails), stated as named `Prop`s.
* `Lemma953`: **Lemma 9.5.3** (lower bound for the core), stated as a named `Prop`.
* `thm954_of`: **Theorem 9.5.4** from Lemmas 9.5.2 and 9.5.3, using Theorem 9.4.7 (`thm947`),
  Lemma 9.4.3 and the collinear combination of segments on each cut.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

/-! ## The floor points of the cuts -/

/-- `W^R_K = b^R_K ∩ {y = 0}`, at abscissa `(a(φ) − 1)/sin χ` (Section 9.4). -/
def WR (θ φ : ℝ) (K : Set ℝ²) : ℝ² :=
  !₂[(supportFn K (al θ φ) - 1) / sin (θ - φ), 0]

/-- `Z^L_K = d^L_K ∩ {y = 0}`, at abscissa `−(b(χ) − 1)/sin χ` (Section 9.4). -/
def ZL (θ φ : ℝ) (K : Set ℝ²) : ℝ² :=
  !₂[-(supportFn K (be (θ - φ)) - 1) / sin (θ - φ), 0]

theorem inner_WR_u_al (hχ : sin (θ - φ) ≠ 0) :
    ⟪WR θ φ K, u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
  rw [inner_u_al]
  simp only [WR, vec_coord_zero, vec_coord_one]
  field_simp
  ring

theorem inner_ZL_u_be (hχ : sin (θ - φ) ≠ 0) :
    ⟪ZL θ φ K, u (be (θ - φ))⟫ = supportFn K (be (θ - φ)) - 1 := by
  rw [inner_u_be]
  simp only [ZL, vec_coord_zero, vec_coord_one]
  field_simp
  ring

/-! ## Collinear segments (Lemma 9.2.1) -/

theorem segJ_antisymm (p q : ℝ²) : segJ p q = -segJ q p := by
  simp only [segJ, cross]; ring

/-- Three points on a common line `{p · u_t = k}` span zero signed area:
`J(p, q) + J(q, r) + J(r, p) = 0`. -/
theorem segJ_cycle_eq_zero {p q r : ℝ²} {t k : ℝ} (hp : ⟪p, u t⟫ = k) (hq : ⟪q, u t⟫ = k)
    (hr : ⟪r, u t⟫ = k) : segJ p q + segJ q r + segJ r p = 0 := by
  rw [inner_eq, u_coord_zero, u_coord_one] at hp hq hr
  have h := cos_sq_add_sin_sq t
  simp only [segJ, cross]
  set c := cos t
  set s := sin t
  have e : p 0 * q 1 - p 1 * q 0 + (q 0 * r 1 - q 1 * r 0) + (r 0 * p 1 - r 1 * p 0) = 0 := by
    linear_combination ((r 1 - p 1) * c - (r 0 - p 0) * s) * (hq.trans hp.symm) -
      ((q 1 - p 1) * c - (q 0 - p 0) * s) * (hr.trans hp.symm) -
      ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) * h
  linear_combination (1 / 2) * e

/-! ## Lemma 9.4.3 (first claim): the tail half-planes are disjoint -/

/-- **Lemma 9.4.3 (first claim).** Under (W), no point of height at most one lies in both tail half-planes
`H̆^R = H^b_K(φ)` and `H̆^L = H^d_K(χ)`. -/
theorem inter_hpB_hpD_eq_empty (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hW : WidthCond θ φ K) {p : ℝ²} (hp1 : p 1 ≤ 1) (hB : p ∈ hpB θ K φ)
    (hD : p ∈ hpD K (θ - φ)) : False := by
  simp only [hpB, hpD, mem_ofPred_eq, inner_u_al, inner_u_be] at hB hD
  have hc : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  unfold WidthCond at hW
  nlinarith

/-! ## Lemmas 9.5.2 and 9.5.3 -/

/-- **Lemma 9.5.2** (tails, right): for `K ∈ K^i_θ` with `N(K) ⊆ K` and `B = B_K`,
`|N(K) ∩ H̆^R| ≥ J(X_B, W^R_K) − J(b_B)`, where `X_B = v⁺_B(α(φ) + π)` and
`b_B = u_B^{α(φ)+π, 3π/2}`. -/
def Lemma952R : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    IsInjCapθ θ φ K → nicheθ θ θ K ⊆ K →
      segJ (vtxP (Bcut θ φ K) (al θ φ + π)) (WR θ φ K) -
          arcJ (Bcut θ φ K) (al θ φ + π) (3 * π / 2) ≤
        (volume (nicheθ θ θ K ∩ hpB θ K φ)).toReal

/-- **Lemma 9.5.2** (tails, left): for `K ∈ K^i_θ` with `N(K) ⊆ K` and `D = D_K`,
`|N(K) ∩ H̆^L| ≥ J(Z^L_K, Y_D) − J(d_D)`, where `Y_D = v⁻_D(β(χ) + π)` and
`d_D = u_D^{3π/2, β(χ)+π}`. -/
def Lemma952L : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    IsInjCapθ θ φ K → nicheθ θ θ K ⊆ K →
      segJ (ZL θ φ K) (vtxM (Dcut θ φ K) (be (θ - φ) + π)) -
          arcJ (Dcut θ φ K) (3 * π / 2) (be (θ - φ) + π) ≤
        (volume (nicheθ θ θ K ∩ hpD K (θ - φ))).toReal

/-- **Lemma 9.5.3** (lower bound for the core): for `K ∈ K^i_θ`,
`|N(K) ∖ (H̆^R ∪ H̆^L)| ≥ J(W^R_K, q^R) + J(q_K|_I) + J(q^L, Z^L_K)`, with `q^R = q_K(φ)`,
`q^L = q_K(χ)` and `I = [φ, χ]`. -/
def Lemma953 : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    IsInjCapθ θ φ K →
      segJ (WR θ φ K) (innerC θ K φ) + curveJ (innerC θ K) φ (θ - φ) +
          segJ (innerC θ K (θ - φ)) (ZL θ φ K) ≤
        (volume (nicheθ θ θ K \ (hpB θ K φ ∪ hpD K (θ - φ)))).toReal

/-! ## Theorem 9.5.4 -/

/-- The niche splits into the two tails and the core (Lemma 9.4.3 makes the tails disjoint). -/
theorem volume_nicheθ_split (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hK : IsInjCapθ θ φ K) (hN : nicheθ θ θ K ⊆ K) :
    (volume (nicheθ θ θ K)).toReal =
      (volume (nicheθ θ θ K ∩ hpB θ K φ)).toReal +
        (volume (nicheθ θ θ K ∩ hpD K (θ - φ))).toReal +
          (volume (nicheθ θ θ K \ (hpB θ K φ ∪ hpD K (θ - φ)))).toReal := by
  set N := nicheθ θ θ K
  set HR := hpB θ K φ
  set HL := hpD K (θ - φ)
  have hfin : volume N ≠ ⊤ :=
    ne_top_of_le_ne_top hK.isCap.isCompact.measure_lt_top.ne (measure_mono hN)
  have hRm : MeasurableSet HR := (isClosed_hpB θ K φ).measurableSet
  have hLm : MeasurableSet HL := (isClosed_hpD K (θ - φ)).measurableSet
  have h1 := measure_inter_add_sdiff (μ := volume) N hRm
  have h2 := measure_inter_add_sdiff (μ := volume) (N \ HR) hLm
  have e1 : N \ HR ∩ HL = N ∩ HL := by
    ext p
    simp only [mem_inter_iff, mem_sdiff]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hR => ?_⟩, h.2⟩⟩
    have hp1 : p 1 ≤ 1 := by
      have := le_supportFn hK.isCap.isCompact (hN h.1) (π / 2)
      rwa [hK.isCap.supp_top, inner_u_pi_div_two] at this
    exact inter_hpB_hpD_eq_empty hθ1 hφ0 hφθ hK.width hp1 hR h.2
  have e2 : (N \ HR) \ HL = N \ (HR ∪ HL) := sdiff_sdiff
  rw [e1, e2] at h2
  rw [← h2] at h1
  have hfR : volume (N ∩ HR) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hfL : volume (N ∩ HL) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hfC : volume (N \ (HR ∪ HL)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  rw [← h1, ENNReal.toReal_add hfR (ENNReal.add_ne_top.2 ⟨hfL, hfC⟩),
    ENNReal.toReal_add hfL hfC, add_assoc]

/-- **Theorem 9.5.4** (`A(K) ≤ Q_θ(K, B_K, D_K)`), from Lemmas 9.5.2 and 9.5.3. The niche lies
in `K ⊆ P`, so the cuts separate its two tails (Lemma 9.4.3). Subtracting the three bounds from
`|K|`, the straight segments on each cut combine by collinearity:
`−J(X_B, W^R_K) − J(W^R_K, q^R) = J(q^R, X_B)` and `−J(q^L, Z^L_K) − J(Z^L_K, Y_D) = J(Y_D, q^L)`.
The contact points lie on the cuts by the equality cases of Theorem 9.4.7. -/
theorem thm954_of (h952R : Lemma952R) (h952L : Lemma952L) (h953 : Lemma953) : Thm954 := by
  intro θ φ K hθ0 hθ1 hφ0 hφ1 hK hN
  have hT := thm947 θ φ K hθ0 hθ1 hφ0 hφ1 hK hN
  have hχ : sin (θ - φ) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hcθ : 1 + cos θ ≠ 0 := by
    have : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
    linarith
  -- the right cut `b^R_K = {p · u_{α(φ)} = a(φ) − 1}`
  have hX : ⟪vtxP (Bcut θ φ K) (al θ φ + π), u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
    have h := inner_vtxP_u (Bcut θ φ K) (al θ φ + π)
    rw [u_add_pi, inner_neg_right] at h
    linarith [hT.wallB_left]
  have hR := segJ_cycle_eq_zero hX (inner_WR_u_al (K := K) hχ)
    (inner_innerC_u_al hsθ hcθ K φ)
  -- the left cut `d^L_K = {p · u_{β(χ)} = b(χ) − 1}`
  have hY : ⟪vtxM (Dcut θ φ K) (be (θ - φ) + π), u (be (θ - φ))⟫ =
      supportFn K (be (θ - φ)) - 1 := by
    have h := inner_vtxM_u (Dcut θ φ K) (be (θ - φ) + π)
    rw [u_add_pi, inner_neg_right] at h
    linarith [hT.wallD_right]
  have hL := segJ_cycle_eq_zero (inner_innerC_u_be hsθ hcθ K (θ - φ))
    (inner_ZL_u_be (K := K) hχ) hY
  have e1 := h952R θ φ K hθ0 hθ1 hφ0 hφ1 hK hN
  have e2 := h952L θ φ K hθ0 hθ1 hφ0 hφ1 hK hN
  have e3 := h953 θ φ K hθ0 hθ1 hφ0 hφ1 hK
  have hsplit := volume_nicheθ_split hθ1 hφ0 (by linarith) hK hN
  unfold areaθ Qθ
  linarith

end AngledSofa.Acute
