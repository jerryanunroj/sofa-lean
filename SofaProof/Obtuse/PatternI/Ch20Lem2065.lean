import SofaProof.Obtuse.PatternI.Ch20Lem2064

/-!
# Lemma 20.6.5 (translation) from the overlap bound of Lemma 20.6.4

Lemma 20.6.4 (horizontal overlap) asserts, under the separation (20.8), that `R` and `L` are
disjoint and cover `S` (proved in `Ch20Lem2064`), and that `max_L z₁ − min_R z₁ < τ⁻¹`, where
`τ⁻¹ = cot(θ/2)`. The second part is the named input `Lem2064overlap`.

Here we prove Lemma 20.6.5, `Lem2065feas`, from `Lem2064overlap`. With `γ = π − θ` and
`ν₀ = max(ν, π/2 − γ)`, every strip alternative of the wedge criterion survives the translation
`R ↦ R + ε v_{ν₀}` for all small `ε > 0`. As in the printed proof:

* *Directions far from the vertical* (`|ψ − π/2| ≥ γ`): the only cross projections that grow are
  bounded by `τ⁻¹ sin ζ + |cos ζ| ≤ 1` (`cone_far`) with a uniform margin, by compactness.
* *Directions near the vertical* (`|ψ − π/2| ≤ γ`): the contact of `R` (resp. `L`) on the
  common tangent dominates the other piece (the split margin (20.9), `gen_lstar`, `gen_rstar`).
  So a small translation cannot change which piece supplies the support.
* The top stays fixed and the displacement is upward, so `S_ε ⊆ P`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- **Lemma 20.6.4** (horizontal overlap, the remaining part): under (20.8) for
`π/2 < θ ≤ θc` and `S` with interval projection, `max_L z₁ − min_R z₁ < τ⁻¹ = cot(θ/2)`.
It is stated pointwise, which is equivalent for the nonempty compact pieces. -/
def Lem2064overlap : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ S ∈ classI θ, (∃ a b : ℝ, projX S = Icc a b) →
    ∀ w ∈ Icc 0 θ, ∀ ν : ℝ, SepAt θ S w ν →
      ∀ l ∈ pieceL θ S w, ∀ r ∈ pieceR θ S w, l 0 - r 0 < cot (θ / 2)

/-! ## Elementary angle facts -/

/-- `τ⁻¹ cos φ + |sin φ| ≤ 1` for `|φ| ≤ θ − π/2`, with `τ⁻¹ = cot(θ/2)`. -/
theorem cone_far {θ φ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (h1 : π / 2 - θ ≤ φ)
    (h2 : φ ≤ θ - π / 2) : cot (θ / 2) * cos φ + |sin φ| ≤ 1 := by
  have hs2 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have k1 : cos (θ / 2 - φ) ≤ sin (θ / 2) := by
    rw [← cos_pi_div_two_sub (θ / 2)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have k2 : cos (θ / 2 + φ) ≤ sin (θ / 2) := by
    rw [← cos_pi_div_two_sub (θ / 2)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_sub] at k1
  rw [cos_add] at k2
  rw [cot_eq_cos_div_sin, show cos (θ / 2) / sin (θ / 2) * cos φ =
    cos (θ / 2) * cos φ / sin (θ / 2) by ring, div_add' _ _ _ hs2.ne', div_le_one hs2]
  rcases abs_cases (sin φ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

/-- On `[a, b] ⊆ [0, π]` the sine is at least its smaller endpoint value. -/
theorem sin_ge_min {a b y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hyb : y ≤ b) (hb : b ≤ π) :
    min (sin a) (sin b) ≤ sin y := by
  rcases le_total y (π / 2) with h | h
  · exact (min_le_left _ _).trans
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hay)
  · refine (min_le_right _ _).trans ?_
    rw [← sin_pi_sub b, ← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem le_of_mul_le_of_nonpos {D y z : ℝ} (h0 : 0 < D) (h1 : D ≤ 1) (hz : z ≤ 0)
    (h : D * y ≤ z) : y ≤ z := by
  rcases le_or_gt y 0 with hy | hy
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hy)]
  · nlinarith [mul_pos h0 hy]

/-- The split margin (20.9), first form: if `x · u_ν ≤ 0` and `x · u_α ≥ c`, then for
`ν ≤ ψ ≤ α + π`, `sin(ν − α) (x · u_ψ) ≤ −sin(ψ − ν) c` (decompose `u_ψ` along `u_ν` and
`−u_α`). -/
theorem gen_lstar {α ν ψ c : ℝ} {x : ℝ²} (hαν : α < ν) (hνψ : ν ≤ ψ) (hψ : ψ ≤ α + π)
    (hxν : ⟪x, u ν⟫ ≤ 0) (hxα : c ≤ ⟪x, u α⟫) :
    sin (ν - α) * ⟪x, u ψ⟫ ≤ -(sin (ψ - ν) * c) := by
  have h := AngledSofa.Obtuse.PatternI.sin_mul_inner_u x ν (α + π) ψ
  rw [u_add_pi, inner_neg_right] at h
  have e : sin (α + π - ν) = sin (ν - α) := by
    rw [show α + π - ν = (α - ν) + π by ring, sin_add_pi, show α - ν = -(ν - α) by ring,
      sin_neg, neg_neg]
  rw [e] at h
  have h1 : 0 ≤ sin (α + π - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (ψ - ν) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left hxα h2, mul_le_mul_of_nonneg_left hxν h1]

/-- The split margin (20.9), second form: if `x · u_ν ≤ 0` and `x · u_β ≥ c`, then for
`β − π ≤ ψ ≤ ν`, `sin(β − ν) (x · u_ψ) ≤ −sin(ν − ψ) c`. -/
theorem gen_rstar {β ν ψ c : ℝ} {x : ℝ²} (hνβ : ν < β) (hψν : ψ ≤ ν) (hψ : β - π ≤ ψ)
    (hxν : ⟪x, u ν⟫ ≤ 0) (hxβ : c ≤ ⟪x, u β⟫) :
    sin (β - ν) * ⟪x, u ψ⟫ ≤ -(sin (ν - ψ) * c) := by
  have h := AngledSofa.Obtuse.PatternI.sin_mul_inner_u x (β - π) ν ψ
  have hu : u (β - π) = -u β := by
    have := u_add_pi (β - π)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  rw [hu, inner_neg_right] at h
  have e : sin (ν - (β - π)) = sin (β - ν) := by
    rw [show ν - (β - π) = (ν - β) + π by ring, sin_add_pi, show ν - β = -(β - ν) by ring,
      sin_neg, neg_neg]
  rw [e] at h
  have h1 : 0 ≤ sin (ν - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (ψ - (β - π)) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left hxβ h1, mul_le_mul_of_nonneg_left hxν h2]

/-! ## Lemma 20.6.5 -/

/-- **Lemma 20.6.5** (translation) from the overlap bound of **Lemma 20.6.4**. -/
theorem lem2065feas_of (hov : Lem2064overlap) : Lem2065feas := by
  intro θ h0 hθc S hS hint w hw ν hsep
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hov' := hov θ h0 hθc S hS hint w hw ν hsep
  have hdisj := pieces_disjoint hθ0 hθπ hS.1 hsep
  obtain ⟨hRne, hLne, hν0, hνπ, hαν, hνβ, hRν, hLν, -⟩ := hsep
  obtain ⟨hSc, hSP, hShall⟩ := hS
  have hw0 : 0 ≤ w := hw.1
  have hwθ : w ≤ θ := hw.2
  have hal : al θ w = w + (π / 2 - θ) := rfl
  have hbe : be w = w + π / 2 := rfl
  set q := innerC θ S w with hq
  have hcl : ∀ γ, IsClosed {z : ℝ² | 0 ≤ ⟪z - q, u γ⟫} := fun γ =>
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hRc : IsCompact (pieceR θ S w) := hSc.inter_right (hcl (al θ w))
  have hLc : IsCompact (pieceL θ S w) := hSc.inter_right (hcl (be w))
  have hLS : pieceL θ S w ⊆ S := inter_subset_left
  have hRS : pieceR θ S w ⊆ S := inter_subset_left
  have hP : ∀ z ∈ S, 0 ≤ z 1 ∧ z 1 ≤ 1 := fun z hz => hSP hz
  -- contacts on the common tangent
  obtain ⟨ls, hlsL, hlsν⟩ := exists_supportFn_eq hLc hLne ν
  obtain ⟨rs, hrsR, hrsν⟩ := exists_supportFn_eq hRc hRne ν
  rw [hLν] at hlsν
  rw [hRν] at hrsν
  have hAls : ⟪ls - q, u (al θ w)⟫ < 0 := by
    by_contra h
    push Not at h
    exact Set.disjoint_left.1 hdisj ⟨hlsL.1, h⟩ hlsL
  have hBrs : ⟪rs - q, u (be w)⟫ < 0 := by
    by_contra h
    push Not at h
    exact Set.disjoint_left.1 hdisj hrsR ⟨hrsR.1, h⟩
  set c := -⟪ls - q, u (al θ w)⟫ with hc
  set c' := -⟪rs - q, u (be w)⟫ with hc'
  have hc0 : 0 < c := by linarith
  have hc'0 : 0 < c' := by linarith
  -- the overlap margin
  set x := cot (θ / 2) with hx
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ l ∈ pieceL θ S w, ∀ r ∈ pieceR θ S w, l 0 - r 0 ≤ x - δ := by
    obtain ⟨p, hp, hmax⟩ := (hLc.prod hRc).exists_isMaxOn (hLne.prod hRne)
      (f := fun p : ℝ² × ℝ² => p.1 0 - p.2 0) (by fun_prop)
    refine ⟨x - (p.1 0 - p.2 0), by linarith [hov' p.1 hp.1 p.2 hp.2], fun l hl r hr => ?_⟩
    have := isMaxOn_iff.1 hmax (l, r) ⟨hl, hr⟩
    dsimp only at this
    linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hfar : ∀ l ∈ pieceL θ S w, ∀ r ∈ pieceR θ S w, ∀ φ, π / 2 - θ ≤ φ → φ ≤ θ - π / 2 →
      ∀ y : ℝ, |y| ≤ 1 → (l 0 - r 0) * cos φ + y * sin φ ≤ 1 - δ * sin θ := by
    intro l hl r hr φ h1 h2 y hy
    have hcos : sin θ ≤ cos φ := by
      rw [← cos_abs φ, ← cos_sub_pi_div_two θ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (abs_le.2 ⟨by linarith, h2⟩)
    have hcone := cone_far hθ0 hθπ h1 h2
    have hl0 := hδb l hl r hr
    have hys : y * sin φ ≤ |sin φ| := by
      calc y * sin φ ≤ |y * sin φ| := le_abs_self _
        _ = |y| * |sin φ| := abs_mul _ _
        _ ≤ 1 * |sin φ| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
        _ = |sin φ| := one_mul _
    have hcpos : 0 ≤ cos φ := hs.le.trans hcos
    linarith [mul_le_mul_of_nonneg_right hl0 hcpos, mul_le_mul_of_nonneg_left hcos hδ.le]
  -- the angle `ν₀`
  set ν0 := max ν (θ - π / 2) with hν0def
  have hν0ge : ν ≤ ν0 := le_max_left _ _
  have hν0ge' : θ - π / 2 ≤ ν0 := le_max_right _ _
  have hν0lt : ν0 < π / 2 := max_lt hνπ (by linarith)
  have hν0eq : ν0 = ν ∨ (ν < θ - π / 2 ∧ ν0 = θ - π / 2) := by
    rcases le_or_gt (θ - π / 2) ν with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨h, max_eq_right h.le⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ν < θ - π / 2 → ∀ ψ, θ - π / 2 ≤ ψ → ψ ≤ 3 * π / 2 - θ →
      m ≤ sin (ψ - ν) := by
    by_cases h : ν < θ - π / 2
    · refine ⟨min (sin (θ - π / 2 - ν)) (sin (3 * π / 2 - θ - ν)),
        lt_min (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
          (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
        fun _ ψ h1 h2 => sin_ge_min (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  -- the split margins
  have hD'0 : 0 < sin (ν - al θ w) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hal, hbe])
  have hD0 : 0 < sin (be w - ν) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hal, hbe])
  have hLstar : ∀ r ∈ pieceR θ S w, ∀ ψ, ν ≤ ψ → ψ ≤ al θ w + π →
      ⟪r - ls, u ψ⟫ ≤ -(sin (ψ - ν) * c) := by
    intro r hr ψ h1 h2
    have hxν : ⟪r - ls, u ν⟫ ≤ 0 := by
      rw [inner_sub_left]; linarith [le_supportFn hSc hr.1 ν]
    have hxα : c ≤ ⟪r - ls, u (al θ w)⟫ := by
      have hAr : 0 ≤ ⟪r - q, u (al θ w)⟫ := hr.2
      rw [show r - ls = (r - q) - (ls - q) by abel, inner_sub_left]
      linarith
    have := gen_lstar hαν h1 h2 hxν hxα
    have hsn : 0 ≤ sin (ψ - ν) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    exact le_of_mul_le_of_nonpos hD'0 (sin_le_one _) (neg_nonpos.2 (mul_nonneg hsn hc0.le)) this
  have hRstar : ∀ l ∈ pieceL θ S w, ∀ ψ, be w - π ≤ ψ → ψ ≤ ν →
      ⟪l - rs, u ψ⟫ ≤ -(sin (ν - ψ) * c') := by
    intro l hl ψ h1 h2
    have hxν : ⟪l - rs, u ν⟫ ≤ 0 := by
      rw [inner_sub_left]; linarith [le_supportFn hSc hl.1 ν]
    have hxβ : c' ≤ ⟪l - rs, u (be w)⟫ := by
      have hBl : 0 ≤ ⟪l - q, u (be w)⟫ := hl.2
      rw [show l - rs = (l - q) - (rs - q) by abel, inner_sub_left]
      linarith
    have := gen_rstar hνβ h2 h1 hxν hxβ
    have hsn : 0 ≤ sin (ν - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hbe])
    exact le_of_mul_le_of_nonpos hD0 (sin_le_one _) (neg_nonpos.2 (mul_nonneg hsn hc'0.le)) this
  have hRtop : ∀ r ∈ pieceR θ S w, r 1 ≤ ls 1 - cos ν * c := by
    intro r hr
    have := hLstar r hr (π / 2) hνπ.le (by linarith [hal])
    rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two, sin_pi_div_two_sub] at this
    simp only [PiLp.sub_apply, mul_zero, mul_one, zero_add] at this
    linarith
  -- the margin `ε₀`
  refine ⟨min (min c c') (min (δ * sin θ) (m * c)),
    lt_min (lt_min hc0 hc'0) (lt_min (mul_pos hδ hs) (mul_pos hm0 hc0)), fun ε hε hεlt => ?_⟩
  have hεc : ε ≤ c := hεlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεc' : ε ≤ c' := hεlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : ε ≤ δ * sin θ := hεlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεm : ε ≤ m * c := hεlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd : ∀ ψ, ⟪ε • v ν0, u ψ⟫ = ε * sin (ψ - ν0) := by
    intro ψ
    rw [real_inner_smul_left, inner_u_decomp]
    simp only [v_coord_zero, v_coord_one]
    rw [sin_sub]
    ring
  -- the wedge alternative at a point of `L`
  have keyL : ∀ ψ, π / 2 - θ ≤ ψ → ψ ≤ π / 2 + θ → ∀ p ∈ pieceL θ S w,
      (∀ z ∈ S, ⟪z - p, u ψ⟫ ≤ 1) →
      ∀ z ∈ pieceL θ S w ∪ (· + ε • v ν0) '' pieceR θ S w, ⟪z - p, u ψ⟫ ≤ 1 := by
    intro ψ h1 h2 p hp hWB z hz
    rcases hz with hz | ⟨r, hr, rfl⟩
    · exact hWB z (hLS hz)
    · rw [show r + ε • v ν0 - p = (r - p) + ε • v ν0 by abel, inner_add_left, hd]
      rcases le_or_gt ψ ν0 with h3 | h3
      · have : sin (ψ - ν0) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        linarith [hWB r (hRS hr), mul_le_mul_of_nonneg_left this hε.le]
      rcases le_or_gt ψ (3 * π / 2 - θ) with h4 | h4
      · -- near the vertical: the contact of `L` on the common tangent
        have e1 : ⟪r - p, u ψ⟫ = ⟪r - ls, u ψ⟫ + ⟪ls - p, u ψ⟫ := by
          rw [← inner_add_left]; congr 1; abel
        have hb := hLstar r hr ψ (by linarith) (by linarith [hal])
        have hw1 := hWB ls (hLS hlsL)
        have hsn : 0 ≤ sin (ψ - ν) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rcases hν0eq with h5 | ⟨h5, h6⟩
        · rw [h5]
          linarith [mul_le_mul_of_nonneg_right hεc hsn]
        · have hm' := hm h5 ψ (by linarith) h4
          linarith [mul_le_mul_of_nonneg_left (sin_le_one (ψ - ν0)) hε.le,
            mul_le_mul_of_nonneg_right hm' hc0.le]
      · -- far from the vertical, left-facing: the overlap bound
        have e : ⟪r - p, u ψ⟫ = (p 0 - r 0) * cos (π - ψ) + (r 1 - p 1) * sin (π - ψ) := by
          rw [inner_u_decomp, cos_pi_sub, sin_pi_sub]
          simp only [PiLp.sub_apply]
          ring
        have hy : |r 1 - p 1| ≤ 1 := abs_le.2
          ⟨by linarith [hP r (hRS hr), hP p (hLS hp)], by linarith [hP r (hRS hr), hP p (hLS hp)]⟩
        have hf := hfar p hp r hr (π - ψ) (by linarith) (by linarith) _ hy
        linarith [mul_le_mul_of_nonneg_left (sin_le_one (ψ - ν0)) hε.le]
  -- the wedge alternative at a point of `R + ε v_{ν₀}`
  have keyR : ∀ ψ, π / 2 - θ ≤ ψ → ψ ≤ π / 2 + θ → ∀ p ∈ pieceR θ S w,
      (∀ z ∈ S, ⟪z - p, u ψ⟫ ≤ 1) →
      ∀ z ∈ pieceL θ S w ∪ (· + ε • v ν0) '' pieceR θ S w,
        ⟪z - (p + ε • v ν0), u ψ⟫ ≤ 1 := by
    intro ψ h1 h2 p hp hWB z hz
    rcases hz with hz | ⟨r, hr, rfl⟩
    · rw [show z - (p + ε • v ν0) = (z - p) - ε • v ν0 by abel, inner_sub_left, hd]
      rcases le_or_gt ν0 ψ with h3 | h3
      · have : 0 ≤ sin (ψ - ν0) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith [hWB z (hLS hz), mul_nonneg hε.le this]
      rcases le_or_gt (θ - π / 2) ψ with h4 | h4
      · -- near the vertical: the contact of `R` on the common tangent
        have h5 : ν0 = ν := by
          rcases hν0eq with h | ⟨_, h⟩
          · exact h
          · linarith
        rw [h5] at h3 ⊢
        have e1 : ⟪z - p, u ψ⟫ = ⟪z - rs, u ψ⟫ + ⟪rs - p, u ψ⟫ := by
          rw [← inner_add_left]; congr 1; abel
        have hb := hRstar z hz ψ (by linarith [hbe]) h3.le
        have hw1 := hWB rs (hRS hrsR)
        have hsn : 0 ≤ sin (ν - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [← neg_sub ν ψ, sin_neg]
        linarith [mul_le_mul_of_nonneg_right hεc' hsn]
      · -- far from the vertical, right-facing: the overlap bound
        have e : ⟪z - p, u ψ⟫ = (z 0 - p 0) * cos ψ + (z 1 - p 1) * sin ψ := by
          rw [inner_u_decomp]
          simp only [PiLp.sub_apply]
        have hy : |z 1 - p 1| ≤ 1 := abs_le.2
          ⟨by linarith [hP p (hRS hp), hP z (hLS hz)], by linarith [hP p (hRS hp), hP z (hLS hz)]⟩
        have hf := hfar z hz p hp ψ h1 (by linarith) _ hy
        linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (ψ - ν0)) hε.le]
    · rw [add_sub_add_right_eq_sub]
      exact hWB r (hRS hr)
  have hSεc : IsCompact (pieceL θ S w ∪ (· + ε • v ν0) '' pieceR θ S w) :=
    hLc.union (hRc.image (continuous_add_const _))
  refine ⟨hSεc, ?_, ?_⟩
  · rintro z (hz | ⟨r, hr, rfl⟩)
    · exact hSP (hLS hz)
    · have h1 := hP r (hRS hr)
      have h2 := hRtop r hr
      have h3 := hP ls (hLS hlsL)
      have hcν0 : 0 < cos ν0 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hν0lt⟩
      have hcν : 0 ≤ cos ν := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hνπ.le⟩
      have hc1 : cos ν0 ≤ cos ν := cos_le_cos_of_nonneg_of_le_pi hν0.le (by linarith [pi_pos]) hν0ge
      show 0 ≤ (r + ε • v ν0) 1 ∧ (r + ε • v ν0) 1 ≤ 1
      simp only [PiLp.add_apply, PiLp.smul_apply, v_coord_one, smul_eq_mul]
      constructor
      · linarith [mul_pos hε hcν0]
      · linarith [mul_le_mul_of_nonneg_left hc1 hε.le, mul_le_mul_of_nonneg_right hεc hcν]
  · intro t ht
    have hsθ : sin θ ≠ 0 := hs.ne'
    have hSne : S.Nonempty := hLne.mono hLS
    have horig := (exists_subset_hallAt_iff_wb hsθ hSc hSne).1 (hShall t ht)
    refine (exists_subset_hallAt_iff_wb hsθ hSεc (hLne.mono subset_union_left)).2 ?_
    have ha1 : π / 2 - θ ≤ al θ t := by show π / 2 - θ ≤ t + (π / 2 - θ); linarith [ht.1]
    have ha2 : al θ t ≤ π / 2 + θ := by
      show t + (π / 2 - θ) ≤ π / 2 + θ; linarith [ht.2]
    have hb1 : π / 2 - θ ≤ be t := by show π / 2 - θ ≤ t + π / 2; linarith [ht.1]
    have hb2 : be t ≤ π / 2 + θ := by show t + π / 2 ≤ π / 2 + θ; linarith [ht.2]
    rintro p (hp | ⟨r, hr, rfl⟩)
    · rcases horig p (hLS hp) with h | h
      · refine Or.inl fun z hz => ?_
        rw [← u_al_eq_nv]
        exact keyL _ ha1 ha2 p hp (fun z hz => by rw [u_al_eq_nv]; exact h z hz) z hz
      · refine Or.inr fun z hz => ?_
        rw [← u_be_eq_nv]
        exact keyL _ hb1 hb2 p hp (fun z hz => by rw [u_be_eq_nv]; exact h z hz) z hz
    · rcases horig r (hRS hr) with h | h
      · refine Or.inl fun z hz => ?_
        rw [← u_al_eq_nv]
        exact keyR _ ha1 ha2 r hr (fun z hz => by rw [u_al_eq_nv]; exact h z hz) z hz
      · refine Or.inr fun z hz => ?_
        rw [← u_be_eq_nv]
        exact keyR _ hb1 hb2 r hr (fun z hz => by rw [u_be_eq_nv]; exact h z hz) z hz

/-- `Lem2065` (Lemmas 20.6.4 and 20.6.5) from the overlap bound of Lemma 20.6.4. -/
theorem lem2065_of_overlap (hov : Lem2064overlap) : Lem2065 :=
  lem2065_of (lem2065feas_of hov)

end AngledSofa.Obtuse.PatternI
