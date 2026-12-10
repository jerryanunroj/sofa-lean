import SofaProof.Paper.Ch20_L2064

/-!
# Lemma 20.6.5 (Translation), as printed

**Lemma 20.6.5.** Under the hypotheses of Lemma 20.6.4, put `γ = π − θ` and
`ν₀ = max(ν, π/2 − γ)`. For all sufficiently small `ε > 0`,

  `S_ε = L ∪ (R + ε v_{ν₀}) ∈ S(Θ)`,  `|S_ε| = |S|`,  `J_v(S_ε) = J_v(S) + ε |R| cos ν₀`.

The hypotheses of Lemma 20.6.4 are: `π/2 < θ ≤ θc`, `θ/2 ∈ Θ ⊆ [0, θ]`, `S ∈ S(Θ)` nonempty with
interval projection, `u ∈ Θ`, and the separation (20.8) at `u` with normal `ν` (`SepAt θ S u ν`).
Here `π/2 − γ = θ − π/2`, `v_{ν₀} = (−sin ν₀, cos ν₀)` is `Sofa.v ν₀`, `J_v(X) = ∫_X z₂ dz` is
`Jv X`, and `|R|` is `(volume R).toReal`.

The existing `lem2065feas_of` (`Ch20Lem2065.lean`) proves feasibility for `Θ = [0, θ]`; the
feasibility proof below is the same printed argument for a general `Θ`, with the overlap bound
of Lemma 20.6.4 from `Ch20L2064.lem2064_overlap`. The two integral identities follow from the
disjointness of the pieces (Lemma 20.6.4): for `ε` below the distance between the compact pieces
`R` and `L`, the translate `R + ε v_{ν₀}` stays disjoint from `L`.

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2065.lem2065_feas`: feasibility, `S_ε ∈ S(Θ)`.
* `AngledSofa.Obtuse.PatternI.Ch20L2065.lem2065`: **Lemma 20.6.5**, all three clauses.
* `AngledSofa.Obtuse.PatternI.Ch20L2065.lem2065_classI`: the instance `Θ = [0, θ]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2065

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  AngledSofa.Obtuse.PatternI.Ch20L2064
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {S : Set ℝ²} {w ν : ℝ}

/-- **Lemma 20.6.5**, feasibility: under the hypotheses of Lemma 20.6.4 at `u ∈ Θ`, for all
sufficiently small `ε > 0`, `S_ε = L ∪ (R + ε v_{ν₀}) ∈ S(Θ)` with `ν₀ = max(ν, θ − π/2)`. -/
theorem lem2065_feas (h0 : π / 2 < θ) (hθc : θ ≤ θc) {Θ : Set ℝ} (hΘ : Θ ⊆ Icc 0 θ)
    (hmid : θ / 2 ∈ Θ) (hS : S ∈ relaxed θ Θ) (hint : ∃ a b : ℝ, projX S = Icc a b)
    (hw : w ∈ Θ) (hsep : SepAt θ S w ν) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      pieceL θ S w ∪ (· + ε • v (max ν (θ - π / 2))) '' pieceR θ S w ∈ relaxed θ Θ := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hov' := lem2064_overlap h0 hθc hΘ hmid hS hint hw hsep
  have hdisj := pieces_disjoint hθ0 hθπ hS.1 hsep
  obtain ⟨hRne, hLne, hν0, hνπ, hαν, hνβ, hRν, hLν, -⟩ := hsep
  obtain ⟨hSc, hSP, hShall⟩ := hS
  have hw0 : 0 ≤ w := (hΘ hw).1
  have hwθ : w ≤ θ := (hΘ hw).2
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
    have ha1 : π / 2 - θ ≤ al θ t := by show π / 2 - θ ≤ t + (π / 2 - θ); linarith [(hΘ ht).1]
    have ha2 : al θ t ≤ π / 2 + θ := by
      show t + (π / 2 - θ) ≤ π / 2 + θ; linarith [(hΘ ht).2]
    have hb1 : π / 2 - θ ≤ be t := by show π / 2 - θ ≤ t + π / 2; linarith [(hΘ ht).1]
    have hb2 : be t ≤ π / 2 + θ := by show t + π / 2 ≤ π / 2 + θ; linarith [(hΘ ht).2]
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


/-- **Lemma 20.6.5 (Translation).** Let `π/2 < θ ≤ θc`, `θ/2 ∈ Θ ⊆ [0, θ]`, let `S ∈ S(Θ)` be
nonempty with interval projection, `u ∈ Θ`, and assume the separation (20.8) at `u` with normal
`ν`. Put `γ = π − θ` and `ν₀ = max(ν, π/2 − γ)`. For all sufficiently small `ε > 0`,
`S_ε = L ∪ (R + ε v_{ν₀}) ∈ S(Θ)`, `|S_ε| = |S|` and `J_v(S_ε) = J_v(S) + ε |R| cos ν₀`. -/
theorem lem2065 (h0 : π / 2 < θ) (hθc : θ ≤ θc) {Θ : Set ℝ} (hΘ : Θ ⊆ Icc 0 θ)
    (hmid : θ / 2 ∈ Θ) (hS : S ∈ relaxed θ Θ) (hne : S.Nonempty)
    (hint : ∃ a b : ℝ, projX S = Icc a b) (hw : w ∈ Θ) (hsep : SepAt θ S w ν) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w ∈ relaxed θ Θ ∧
      volume (pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w) =
        volume S ∧
      Jv (pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w) =
        Jv S + ε * (volume (pieceR θ S w)).toReal * cos (max ν (π / 2 - (π - θ))) := by
  have hγ : π / 2 - (π - θ) = θ - π / 2 := by ring
  rw [hγ]
  obtain ⟨hdisj, hSRL, -⟩ := lem2064 h0 hθc hΘ hmid hS hne hint hw hsep
  obtain ⟨ε₁, hε₁, hfeas⟩ := lem2065_feas h0 hθc hΘ hmid hS hint hw hsep
  obtain ⟨hRne, hLne, -⟩ := hsep
  set R := pieceR θ S w with hR
  set L := pieceL θ S w with hL
  have hSc := hS.1
  have hRcl : IsClosed R := hSc.isClosed.inter
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
  have hLcl : IsClosed L := hSc.isClosed.inter
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
  have hRc : IsCompact R := hSc.of_isClosed_subset hRcl inter_subset_left
  have hLc : IsCompact L := hSc.of_isClosed_subset hLcl inter_subset_left
  -- the distance between the two pieces
  obtain ⟨⟨r₀, l₀⟩, ⟨hr₀, hl₀⟩, hmin⟩ := (hRc.prod hLc).exists_isMinOn (hRne.prod hLne)
    (continuous_dist.continuousOn)
  set δ := dist r₀ l₀
  have hδ : 0 < δ := dist_pos.2 fun h => hdisj.ne_of_mem hr₀ hl₀ h
  set ν₀ := max ν (θ - π / 2)
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun ε hε hεlt => ?_⟩
  have hεε : ε < ε₁ := hεlt.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hεlt.trans_le (min_le_right _ _)
  set d : ℝ² := ε • v ν₀
  have hd : ‖d‖ = ε := by rw [norm_smul, norm_v, mul_one, Real.norm_of_nonneg hε.le]
  set R' := (· + d) '' R
  have hR'c : IsCompact R' := hRc.image (continuous_add_const d)
  have hdisj' : Disjoint L R' := by
    rw [Set.disjoint_left]
    rintro l hl ⟨r, hr, rfl⟩
    have h1 : dist r (r + d) = ε := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hd]
    have h2 : δ ≤ dist r (r + d) := by
      have := hmin (show (r, r + d) ∈ R ×ˢ L from ⟨hr, hl⟩)
      exact this
    linarith
  have hvolR : volume R' = volume R := volume_translate _ _
  refine ⟨hfeas ε hε hεε, ?_, ?_⟩
  · rw [hSRL, measure_union hdisj' hR'c.measurableSet, hvolR, union_comm,
      measure_union hdisj.symm hRc.measurableSet, add_comm]
  · have hiR : IntegrableOn (fun z : ℝ² => z 1) R :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hRc
    have hiL : IntegrableOn (fun z : ℝ² => z 1) L :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hLc
    have hiR' : IntegrableOn (fun z : ℝ² => z 1) R' :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hR'c
    have hJS : Jv S = Jv R + Jv L := by
      rw [hSRL]; exact setIntegral_union hdisj hLc.measurableSet hiR hiL
    have hJX : Jv (L ∪ R') = Jv L + Jv R' :=
      setIntegral_union hdisj' hR'c.measurableSet hiL hiR'
    have hJR' : Jv R' = Jv R + d 1 * (volume R).toReal := Jv_translate hRc d
    have hd1 : d 1 = ε * cos ν₀ := by simp [d, Sofa.v]
    rw [hJX, hJS, hJR', hd1]
    ring

/-- **Lemma 20.6.5** for `Θ = [0, θ]` (`S ∈ S_I`). -/
theorem lem2065_classI (h0 : π / 2 < θ) (hθc : θ ≤ θc) (hS : S ∈ classI θ)
    (hne : S.Nonempty) (hint : ∃ a b : ℝ, projX S = Icc a b) (hw : w ∈ Icc 0 θ)
    (hsep : SepAt θ S w ν) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w ∈ classI θ ∧
      volume (pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w) =
        volume S ∧
      Jv (pieceL θ S w ∪ (· + ε • v (max ν (π / 2 - (π - θ)))) '' pieceR θ S w) =
        Jv S + ε * (volume (pieceR θ S w)).toReal * cos (max ν (π / 2 - (π - θ))) :=
  lem2065 h0 hθc subset_rfl ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hS hne hint hw hsep

end AngledSofa.Obtuse.PatternI.Ch20L2065
