import SofaProof.Obtuse.PatternI.S1948Point
import SofaProof.Acute.Lem952

/-!
# Theorem 19.4.8: the tails and the functional `Q_θ`

For an admissible pair of cuts `φ < χ` (Definition 19.4.1), the tail regions
`R_B = conv({X_α(φ)} ∪ B_K) ∖ B_K` and `R_D = conv({X_β(χ)} ∪ D_K) ∖ D_K` of Lemma 19.2.2 are
tangent caps: `X_α(φ)` is the vertex of `B_K` between the normals `α(φ) + π` and `3π/2`, and
`X_β(χ)` is the vertex of `D_K` between `3π/2` and `β(χ) + π`. The tangent-cap formula
(`volumeReal_convexHull_insert_vtx2`, the form of Theorem 9.3.1 without Green's theorem) gives
their areas, and the collinearity of `X_α(φ)`, `q(φ)`, `Y_B` on the cut line `Π_α` (and of
`q(χ)`, `X_β(χ)`, `Y_D` on `Π_β`) gives

`|K| − Q_θ(K, B_K, D_K) = J(q|_{[φ,χ]}) + J(q(χ), X_β(χ)) + J(X_α(φ), q(φ)) + |R_B| + |R_D|`

(`tail_identity`). This is the decomposition at the start of the proof of Theorem 19.4.8.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem inner_u_three_pi_div_two' (p : ℝ²) : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, u_add_pi, inner_neg_right, inner_u_pi_div_two]

theorem inner_footAl_u (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (t : ℝ) :
    ⟪footAl θ K t, u (al θ t)⟫ = supportFn K (al θ t) - 1 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    rw [cos_pi] at this; linarith
  have h := wallAz_footAl θ K t
  unfold wallAz at h
  rw [inner_sub_left, inner_innerC_u_al hs hc] at h
  linarith

theorem inner_footBe_u (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (t : ℝ) :
    ⟪footBe θ K t, u (be t)⟫ = supportFn K (be t) - 1 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    rw [cos_pi] at this; linarith
  have h := wallBz_footBe θ K t
  unfold wallBz at h
  rw [inner_sub_left, inner_innerC_u_be hs hc] at h
  linarith

/-- **The tail decomposition** at the start of the proof of Theorem 19.4.8. -/
theorem tail_identity (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {φ χ : ℝ} (hφ : 0 < φ) (hφχ : φ < χ) (hχ : χ < θ) (hA : AdmAl θ φ K) (hB : AdmBe θ χ K) :
    (volume K).toReal - QθI θ φ χ K (Bcut θ φ K) (DcutI χ K) =
      Acute.curveJ (innerC θ K) φ χ + Acute.segJ (innerC θ K χ) (footBe θ K χ) +
        Acute.segJ (footAl θ K φ) (innerC θ K φ) + volume.real (tailB θ φ K) +
        volume.real (tailD θ χ K) := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθπ
    rw [cos_pi] at this; linarith
  have hg : IsGrounded K := by
    obtain ⟨p, hp, hp0⟩ := hA.floor
    exact ⟨p, hp.1, hp0⟩
  have hTr := inTriplesI_of_adm hθ1 hθπ hK hg (by linarith) (by linarith) hA hB
  set B := Bcut θ φ K with hBdef
  set D := DcutI χ K with hDdef
  have hBc := hTr.body_B.isCompact
  have hBconv := hTr.body_B.convex
  have hBne := hTr.body_B.nonempty
  have hDc := hTr.body_D.isCompact
  have hDconv := hTr.body_D.convex
  have hDne := hTr.body_D.nonempty
  -- the support values of the tail bodies at the floor
  have hB3 : supportFn B (3 * π / 2) = 0 := by
    have := hTr.wallB_right
    rw [al_self, show π / 2 + π = 3 * π / 2 by ring, hK.supp_top] at this
    linarith
  have hD3 : supportFn D (3 * π / 2) = 0 := by
    have := hTr.wallD_left
    rw [be_zero, show π / 2 + π = 3 * π / 2 by ring, hK.supp_top] at this
    linarith
  have hfA1 : footAl θ K φ 1 = 0 :=
    footAl_one (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hfB1 : footBe θ K χ 1 = 0 :=
    footBe_one (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  -- the feet are the tangent vertices
  have hsB : sin (3 * π / 2 - (al θ φ + π)) ≠ 0 := by
    rw [show 3 * π / 2 - (al θ φ + π) = θ - φ by simp only [al]; ring]
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsD : sin (be χ + π - 3 * π / 2) ≠ 0 := by
    rw [show be χ + π - 3 * π / 2 = χ by simp only [be]; ring]
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hWB : vtx2 B (al θ φ + π) (3 * π / 2) = footAl θ K φ := by
    refine eq_of_inner_u_eq_two hsB ?_ ?_
    · rw [inner_vtx2_u_left, u_add_pi, inner_neg_right, inner_footAl_u hθ1 hθπ]
      linarith [hTr.wallB_left]
    · rw [inner_vtx2_u_right _ hsB, inner_u_three_pi_div_two', hfA1, hB3, neg_zero]
  have hWD : vtx2 D (3 * π / 2) (be χ + π) = footBe θ K χ := by
    refine eq_of_inner_u_eq_two hsD ?_ ?_
    · rw [inner_vtx2_u_left, inner_u_three_pi_div_two', hfB1, hD3, neg_zero]
    · rw [inner_vtx2_u_right _ hsD, u_add_pi, inner_neg_right, inner_footBe_u hθ1 hθπ]
      linarith [hTr.wallD_right]
  -- the tangent caps
  have hTB := volumeReal_convexHull_insert_vtx2 hBc hBconv hBne (a := al θ φ + π)
    (b := 3 * π / 2) (by simp only [al]; linarith) (by simp only [al]; linarith)
  rw [hWB] at hTB
  have hTD := volumeReal_convexHull_insert_vtx2 hDc hDconv hDne (a := 3 * π / 2)
    (b := be χ + π) (by simp only [be]; linarith) (by simp only [be]; linarith)
  rw [hWD] at hTD
  have hzB : Sofa.segJ (footAl θ K φ) (vtxM B (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero (t := 3 * π / 2) (by rw [inner_u_three_pi_div_two', hfA1, neg_zero])
      (by rw [inner_vtxM_u, hB3])
  have hzD : Sofa.segJ (vtxP D (3 * π / 2)) (footBe θ K χ) = 0 :=
    segJ_eq_zero_of_line_zero (t := 3 * π / 2) (by rw [inner_vtxP_u, hD3])
      (by rw [inner_u_three_pi_div_two', hfB1, neg_zero])
  have hCB := isCompact_convexHull_insert hBc hBconv hBne (footAl θ K φ)
  have hCD := isCompact_convexHull_insert hDc hDconv hDne (footBe θ K χ)
  have hdB := measureReal_sdiff (μ := volume)
    ((subset_insert _ _).trans (subset_convexHull ℝ _)) hBc.isClosed.measurableSet
    hCB.measure_lt_top.ne
  have hdD := measureReal_sdiff (μ := volume)
    ((subset_insert _ _).trans (subset_convexHull ℝ _)) hDc.isClosed.measurableSet
    hCD.measure_lt_top.ne
  -- collinearity on the cut lines
  have hcolB := Acute.segJ_cycle_eq_zero (p := footAl θ K φ) (q := innerC θ K φ)
    (r := vtxP B (al θ φ + π)) (t := al θ φ) (k := supportFn K (al θ φ) - 1)
    (inner_footAl_u hθ1 hθπ K φ) (inner_innerC_u_al hs hc K φ)
    (by
      have h := inner_vtxP_u B (al θ φ + π)
      rw [u_add_pi, inner_neg_right] at h
      linarith [hTr.wallB_left])
  have hcolD := Acute.segJ_cycle_eq_zero (p := innerC θ K χ) (q := footBe θ K χ)
    (r := vtxM D (be χ + π)) (t := be χ) (k := supportFn K (be χ) - 1)
    (inner_innerC_u_be hs hc K χ) (inner_footBe_u hθ1 hθπ K χ)
    (by
      have h := inner_vtxM_u D (be χ + π)
      rw [u_add_pi, inner_neg_right] at h
      linarith [hTr.wallD_right])
  have e1 := Tails.segJ_eq_sofa (vtxP B (al θ φ + π)) (footAl θ K φ)
  have e2 := Tails.segJ_eq_sofa (footBe θ K χ) (vtxM D (be χ + π))
  have e3 := Tails.arcJ_eq_convJ B (al θ φ + π) (3 * π / 2)
  have e4 := Tails.arcJ_eq_convJ D (3 * π / 2) (be χ + π)
  have htB : volume.real (tailB θ φ K) =
      volume.real (convexHull ℝ (insert (footAl θ K φ) B)) - volume.real B := hdB
  have htD : volume.real (tailD θ χ K) =
      volume.real (convexHull ℝ (insert (footBe θ K χ) D)) - volume.real D := hdD
  rw [htB, htD, hTB, hTD, hzB, hzD]
  unfold QθI
  have hKr : volume.real K = (volume K).toReal := rfl
  linarith

end AngledSofa.Obtuse.PatternI
