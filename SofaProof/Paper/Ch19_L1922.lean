import SofaProof.Obtuse.PatternI.S1948Cap
import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Lemma 19.2.2: the decomposition of `Q_θ`

For `π/2 < θ < π`, cuts `0 < φ < χ < θ` and any triple `(K, B, D) ∈ L_θ(φ, χ)`
(Definition 19.2.1, `InTriplesI`), with `X_α(φ) = footAl θ K φ`, `X_β(χ) = footBe θ K χ`,
`Y_B = v⁺_B(α(φ) + π)` and `Y_D = v⁻_D(β(χ) + π)`:

* `|R_B| = J(Y_B, X_α(φ)) − J(b_B)` and `|R_D| = J(X_β(χ), Y_D) − J(d_D)`;
* `Q_θ(K, B, D) = |K| − J(Γ_core) − |R_B| − |R_D|`, with
  `J(Γ_core) = J(q|_I) + J(q(χ), X_β(χ)) + J(X_β(χ), X_α(φ)) + J(X_α(φ), q(φ))`.

This generalizes `PatternI.tail_identity` (stated there for `B = B_K`, `D = D_K`) to every
triple of `L_θ`.

**Representation of `R_B`, `R_D`.** The paper defines `R_B` as the open set bounded by
`[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B`. Here, as in `PatternI.tailB`, it is the tangent cap
`R_B = conv({X_α(φ)} ∪ B) ∖ B` (`regionB`), and `R_D = conv({X_β(χ)} ∪ D) ∖ D` (`regionD`).
`X_α(φ)` is the vertex of `B` between the normals `α(φ) + π` and `3π/2` (`footAl_eq_vtx2`), so
these sets differ from the paper's open sets only by boundary arcs and segments, which are
null. Only areas enter the lemma.

**The second sentence** is in `Ch19_L1922H.lean` (`lem1922H_B`, `lem1922H_D`): the half-plane description
`R_B = H_α(φ)° ∩ {p₂ > 0} ∖ B♯` with `B♯ = ⋂_{ψ ∈ [α(φ)+π, 3π/2]} H_B(ψ)`, and its mirror, up to
null sets.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.L1922

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

variable {θ φ χ : ℝ} {K B D : Set ℝ²}

/-- The tail region `R_B = conv({X_α(φ)} ∪ B) ∖ B` of a triple. -/
def regionB (θ φ : ℝ) (K B : Set ℝ²) : Set ℝ² := convexHull ℝ (insert (footAl θ K φ) B) \ B

/-- The tail region `R_D = conv({X_β(χ)} ∪ D) ∖ D` of a triple. -/
def regionD (θ χ : ℝ) (K D : Set ℝ²) : Set ℝ² := convexHull ℝ (insert (footBe θ K χ) D) \ D

/-- The signed area `J(Γ_core)` of the core cycle
`q|_I · [q(χ), X_β(χ)] · [X_β(χ), X_α(φ)] · [X_α(φ), q(φ)]`, `I = [φ, χ]`. -/
def coreJ (θ φ χ : ℝ) (K : Set ℝ²) : ℝ :=
  Acute.curveJ (innerC θ K) φ χ + Acute.segJ (innerC θ K χ) (footBe θ K χ) +
    Acute.segJ (footBe θ K χ) (footAl θ K φ) + Acute.segJ (footAl θ K φ) (innerC θ K φ)

/-- **Lemma 19.2.2** (Decomposition): for `π/2 < θ < π`, `0 < φ < χ < θ` and
`(K, B, D) ∈ L_θ(φ, χ)`:
`|R_B| = J(Y_B, X_α(φ)) − J(b_B)`, `|R_D| = J(X_β(χ), Y_D) − J(d_D)`, and
`Q_θ(K, B, D) = |K| − J(Γ_core) − |R_B| − |R_D|`. Also `X_α(φ)` and `X_β(χ)` are the tangent
vertices of `B` and `D`, so `R_B`, `R_D` are the regions bounded by the curves of
Definition 19.2.1. -/
theorem lem1922 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hφ : 0 < φ) (hφχ : φ < χ) (hχ : χ < θ)
    (hTr : InTriplesI θ φ χ K B D) :
    vtx2 B (al θ φ + π) (3 * π / 2) = footAl θ K φ ∧
      vtx2 D (3 * π / 2) (be χ + π) = footBe θ K χ ∧
      volume.real (regionB θ φ K B) =
        Acute.segJ (vtxP B (al θ φ + π)) (footAl θ K φ) - Acute.arcJ B (al θ φ + π) (3 * π / 2) ∧
      volume.real (regionD θ χ K D) =
        Acute.segJ (footBe θ K χ) (vtxM D (be χ + π)) - Acute.arcJ D (3 * π / 2) (be χ + π) ∧
      QθI θ φ χ K B D = (volume K).toReal - coreJ θ φ χ K - volume.real (regionB θ φ K B) -
        volume.real (regionD θ χ K D) := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθπ
    rw [cos_pi] at this; linarith
  have hK := hTr.cap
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
  -- the floor segment `[X_β(χ), X_α(φ)]` has zero signed area
  have hfloor : Acute.segJ (footBe θ K χ) (footAl θ K φ) = 0 := by
    simp only [Acute.segJ, Acute.cross, hfA1, hfB1]; ring
  have e1 := Tails.segJ_eq_sofa (vtxP B (al θ φ + π)) (footAl θ K φ)
  have e2 := Tails.segJ_eq_sofa (footBe θ K χ) (vtxM D (be χ + π))
  have e3 := Tails.arcJ_eq_convJ B (al θ φ + π) (3 * π / 2)
  have e4 := Tails.arcJ_eq_convJ D (3 * π / 2) (be χ + π)
  have htB : volume.real (regionB θ φ K B) =
      volume.real (convexHull ℝ (insert (footAl θ K φ) B)) - volume.real B := hdB
  have htD : volume.real (regionD θ χ K D) =
      volume.real (convexHull ℝ (insert (footBe θ K χ) D)) - volume.real D := hdD
  have rB : volume.real (regionB θ φ K B) =
      Acute.segJ (vtxP B (al θ φ + π)) (footAl θ K φ) - Acute.arcJ B (al θ φ + π) (3 * π / 2) := by
    rw [htB, hTB, hzB]; linarith
  have rD : volume.real (regionD θ χ K D) =
      Acute.segJ (footBe θ K χ) (vtxM D (be χ + π)) - Acute.arcJ D (3 * π / 2) (be χ + π) := by
    rw [htD, hTD, hzD]; linarith
  refine ⟨hWB, hWD, rB, rD, ?_⟩
  rw [rB, rD]
  unfold QθI coreJ
  linarith

end AngledSofa.Obtuse.PatternI.L1922
