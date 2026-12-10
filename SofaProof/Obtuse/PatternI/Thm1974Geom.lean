import SofaProof.Obtuse.PatternI.Thm1974Defs

/-!
# Theorem 19.7.4: the geometry of the rhombus

Section 19.7, for a full set `S` of `S_ω` in the rhombus (`Frame`).

## Main statements

* `le_Cpt`: `C` maximizes every projection `p · n(γ)`, `0 ≤ γ ≤ ε`, over the rhombus.
* `le_Ypr`: for `ω ≤ t ≤ π` the outer `β`-wall through `Y'` contains `S`.
* `diff_mem_classI`: the remaining compact set `S \ U` belongs to `S_I`.
* `Uset_subset_Rcut`: the first inequality in `U` puts `U` in `R_ε`.
* `fillet_bounds`: **(19.18)**: `p ∈ R_ε ⇒ |p| ≤ x, p₂ ≤ 1 − cos ε`.
* `oS_nonneg`: the clearance is nonnegative, `o(t) ≥ 0` (so `h ≤ 1`, `h_le_one`).
* `lem1973a`, `lem1973b`: **Lemma 19.7.3** (what a loss implies).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

/-! ## Elementary identities -/

theorem inner_nv_zero (p : ℝ²) : ⟪p, nv 0⟫ = p 1 := by rw [inner_nv]; simp

theorem inner_nv_pi (p : ℝ²) : ⟪p, nv π⟫ = -p 1 := by rw [inner_nv]; simp

theorem inner_nv_neg_pi (p : ℝ²) : ⟪p, nv (-π)⟫ = -p 1 := by rw [inner_nv]; simp

/-- `x sin ε = 1 − cos ε` with `x = tan(ε/2)`. -/
theorem tan_half_mul_sin {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) :
    tan (ε / 2) * sin ε = 1 - cos ε := by
  have h := tan_half_mul h0 (by linarith [pi_pos])
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hsc := sin_sq_add_cos_sq ε
  have e : (tan (ε / 2) * sin ε - (1 - cos ε)) * (1 + cos ε) = 0 := by
    linear_combination (sin ε) * h + hsc
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · linarith

theorem tan_half_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : 0 < tan (ε / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [pi_pos])

theorem tan_half_lt_one {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : tan (ε / 2) < 1 := by
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h := tan_half_mul_sin h0 h1
  have hsc := sin_sq_add_cos_sq ε
  -- `x sin ε = 1 − cos ε < sin ε` since `sin ε + cos ε > 1`
  have : 1 - cos ε < sin ε := by nlinarith
  by_contra hx
  push Not at hx
  nlinarith

theorem inner_Cpt (ε γ : ℝ) : ⟪Cpt ε, nv γ⟫ = tan (ε / 2) * sin γ + cos γ := by
  rw [inner_nv]; simp [Cpt]

theorem inner_Cpt_self {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : ⟪Cpt ε, nv ε⟫ = 1 := by
  rw [inner_Cpt, tan_half_mul_sin h0 h1]; ring

theorem inner_Cpt_zero (ε : ℝ) : ⟪Cpt ε, nv 0⟫ = 1 := by rw [inner_Cpt]; simp

theorem inner_Ypt (θ ε : ℝ) (S : Set ℝ²) (γ : ℝ) :
    ⟪Ypt θ ε S, nv γ⟫ = rOm θ ε S * sin (ε - γ) := by
  rw [inner_nv, sin_sub]; simp [Ypt]; ring

theorem inner_Ypr (θ ε : ℝ) (S : Set ℝ²) (γ : ℝ) :
    ⟪Ypr θ ε S, nv γ⟫ = -(bS S (θ - ε) / sin (θ - ε)) * sin γ := by
  rw [inner_nv]; simp [Ypr]

/-- `Y' · u_β(t) = b(ω) sin t / sin ω`. -/
theorem inner_Ypr_be (θ ε : ℝ) (S : Set ℝ²) (t : ℝ) :
    ⟪Ypr θ ε S, u (be t)⟫ = bS S (θ - ε) * sin t / sin (θ - ε) := by
  rw [u_be_eq_nv, inner_Ypr, sin_neg]; ring

/-! ## Consequences of `Frame` -/

section Frame

variable {θ ε : ℝ} {S : Set ℝ²}

theorem Frame.compact (hF : Frame θ ε S) : IsCompact S := hF.1.1.1

theorem Frame.strip (hF : Frame θ ε S) : S ⊆ Hstrip := hF.1.1.2.1

theorem Frame.nonempty (hF : Frame θ ε S) : S.Nonempty :=
  let ⟨p, hp, _⟩ := hF.2.1.1
  ⟨p, hp⟩

theorem Frame.fit (hF : Frame θ ε S) (hω : 0 ≤ θ - ε) :
    ∀ t ∈ Icc 0 (θ - ε), ∃ y, S ⊆ hallAt θ t y := by
  rw [← uIcc_of_le hω]; exact hF.1.1.2.2

theorem Frame.exit (hF : Frame θ ε S) {p : ℝ²} (hp : p ∈ S) :
    0 ≤ ⟪p, nv ε⟫ ∧ ⟪p, nv ε⟫ ≤ 1 := by
  have h := hF.2.2 hp
  simp only [exitStrip, mem_ofPred_eq, u_al_eq_nv, sub_sub_cancel, sub_self] at h
  exact h

theorem Frame.rhomb (hF : Frame θ ε S) : S ⊆ Rhomb ε := by
  intro p hp
  have h1 := hF.strip hp
  simp only [Hstrip, mem_ofPred_eq] at h1
  exact ⟨h1.1, h1.2, (hF.exit hp).1, (hF.exit hp).2⟩

/-- `b(0) = 1`. -/
theorem Frame.bS_zero (hF : Frame θ ε S) : bS S 0 = 1 := by
  have hb : be 0 = π / 2 := by simp [be]
  apply le_antisymm
  · rw [bS, supportFn_le_iff hF.compact hF.nonempty]
    intro p hp
    rw [hb, inner_u_pi_div_two]
    exact (hF.strip hp).2
  · obtain ⟨p, hp, hp1⟩ := hF.2.1.2.1
    have := le_supportFn hF.compact hp (be 0)
    rw [hb, inner_u_pi_div_two, hp1] at this
    rw [bS, hb]; exact this

end Frame

/-! ## The outer walls through `C` and `Y'` -/

/-- `C` maximizes `p · n(γ)` over the rhombus for `0 ≤ γ ≤ ε`. -/
theorem le_Cpt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {p : ℝ²} (hp : p ∈ Rhomb ε) {γ : ℝ}
    (hγ : γ ∈ Icc 0 ε) : ⟪p, nv γ⟫ ≤ ⟪Cpt ε, nv γ⟫ := by
  obtain ⟨_, hp1, _, hp3⟩ := hp
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h := sin_mul_inner_nv (Cpt ε - p) 0 γ ε
  rw [sub_zero, sub_zero, inner_sub_left, inner_sub_left, inner_sub_left, inner_Cpt_zero,
    inner_Cpt_self h0 h1, inner_nv_zero] at h
  have e1 : 0 ≤ sin (ε - γ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hγ.2]) (by linarith [hγ.1, pi_pos])
  have e2 : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, pi_pos])
  have : 0 ≤ sin ε * (⟪Cpt ε, nv γ⟫ - ⟪p, nv γ⟫) := by
    rw [h]
    exact add_nonneg (mul_nonneg e1 (by linarith)) (mul_nonneg e2 (by linarith))
  have := (mul_nonneg_iff_of_pos_left hs).1 this
  linarith

/-- For `ω ≤ t ≤ π` the outer `β`-wall through `Y'` contains `S`. -/
theorem le_Ypr {θ ε : ℝ} {S : Set ℝ²} (hS : IsCompact S) (hP : S ⊆ Hstrip) (hω0 : 0 < θ - ε)
    (hω1 : θ - ε < π) {p : ℝ²} (hp : p ∈ S) {t : ℝ} (ht : t ∈ Icc (θ - ε) π) :
    ⟪p, u (be t)⟫ ≤ ⟪Ypr θ ε S, u (be t)⟫ := by
  set ω := θ - ε with hω
  have hsω : 0 < sin ω := sin_pos_of_pos_of_lt_pi hω0 hω1
  have h := sin_mul_inner_nv (Ypr θ ε S - p) (-π) (-t) (-ω)
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_nv_neg_pi, inner_nv_neg_pi,
    inner_Ypr, inner_Ypr] at h
  have hY1 : (Ypr θ ε S) 1 = 0 := by simp [Ypr]
  have hb : ⟪p, nv (-ω)⟫ ≤ bS S ω := by
    rw [← u_be_eq_nv]; exact le_supportFn hS hp _
  have hYω : -(bS S ω / sin ω) * sin (-ω) = bS S ω := by
    rw [sin_neg]; field_simp
  rw [hYω, hY1] at h
  have hp1 := (hP hp).1
  have e0 : 0 < sin (-ω - -π) := by
    rw [show -ω - -π = π - ω by ring, sin_pi_sub]; exact hsω
  have e1 : 0 ≤ sin (-ω - -t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have e2 : 0 ≤ sin (-t - -π) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have : 0 ≤ sin (-ω - -π) * (-(bS S ω / sin ω) * sin (-t) - ⟪p, nv (-t)⟫) := by
    rw [h]
    exact add_nonneg (mul_nonneg e1 (by simp only [neg_zero]; linarith))
      (mul_nonneg e2 (by linarith))
  have := (mul_nonneg_iff_of_pos_left e0).1 this
  rw [u_be_eq_nv, inner_Ypr]
  linarith

/-! ## The remaining set `S \ U` -/

section Remain

variable {θ ε : ℝ} {S : Set ℝ²}

theorem isCompact_diff_Uset (hS : IsCompact S) : IsCompact (S \ Uset θ ε S) := by
  set V : Set ℝ² := ⋃ t ∈ Ioc (θ - ε) θ, {p | ⟪p, u (al θ t)⟫ < ⟪Cpt ε, u (al θ t)⟫ - 1 ∧
    ⟪p, u (be t)⟫ < ⟪Ypr θ ε S, u (be t)⟫ - 1} with hVd
  have hV : IsOpen V := isOpen_biUnion fun t _ =>
    (isOpen_lt (continuous_inner_u _) continuous_const).inter
      (isOpen_lt (continuous_inner_u _) continuous_const)
  have : S \ Uset θ ε S = S \ V := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => h2 ?_⟩
      simp only [hVd, mem_iUnion] at h
      obtain ⟨t, ht, hh⟩ := h
      exact ⟨h1, t, ht, hh⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => h2 ?_⟩
      obtain ⟨_, t, ht, hh⟩ := h
      exact mem_biUnion ht hh
  rw [this]
  exact hS.diff hV

/-- The remaining compact set `S \ U` belongs to `S_I`. -/
theorem diff_mem_classI (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hF : Frame θ ε S) : S \ Uset θ ε S ∈ classI θ := by
  have hω0 : 0 < θ - ε := by linarith
  have hω1 : θ - ε < π := by linarith
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ1).ne'
  refine ⟨isCompact_diff_Uset hF.compact, sdiff_subset.trans hF.strip, fun t ht => ?_⟩
  by_cases htω : t ≤ θ - ε
  · obtain ⟨y, hy⟩ := hF.fit hω0.le t ⟨ht.1, htω⟩
    exact ⟨y, sdiff_subset.trans hy⟩
  push Not at htω
  rcases (S \ Uset θ ε S).eq_empty_or_nonempty with he | hne
  · exact ⟨0, by rw [he]; exact empty_subset _⟩
  rw [exists_subset_hallAt_iff_wb hsθ (isCompact_diff_Uset hF.compact) hne]
  intro p hp
  have hnot : ¬ (⟪p, u (al θ t)⟫ < ⟪Cpt ε, u (al θ t)⟫ - 1 ∧
      ⟪p, u (be t)⟫ < ⟪Ypr θ ε S, u (be t)⟫ - 1) :=
    fun h => hp.2 ⟨hp.1, t, ⟨htω, ht.2⟩, h⟩
  rcases not_and_or.1 hnot with h | h
  · left
    intro r hr
    push Not at h
    have := le_Cpt hε0 hε1 (hF.rhomb hr.1) (γ := θ - t) ⟨by linarith [ht.2], by linarith⟩
    rw [u_al_eq_nv] at h
    rw [inner_sub_left]
    linarith
  · right
    intro r hr
    push Not at h
    have := le_Ypr hF.compact hF.strip hω0 hω1 hr.1 (t := t) ⟨htω.le, by linarith [ht.2]⟩
    rw [inner_sub_left, ← u_be_eq_nv]
    linarith

/-- The first inequality in the definition of `U` puts `U` in `R_ε`. -/
theorem Uset_subset_Rcut (hF : Frame θ ε S) : Uset θ ε S ⊆ Rcut ε := by
  rintro p ⟨hp, t, ht, h, -⟩
  refine ⟨hF.rhomb hp, θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  rw [inner_sub_left, ← u_al_eq_nv]
  linarith

end Remain

/-! ## (19.18) -/

/-- The algebraic core of (19.18). With `d = C − p = l n(0) + m n(ε)`, both endpoint
projections of `d` are at most one while an intermediate one exceeds one; then `l, m ≥ 0`,
`l + m > 1`, and `|p|² = x² + 1 − 2(l + m) + l d·n(0) + m d·n(ε) < x²`. -/
theorem fillet_core {x se ce sg cg p0 p1 : ℝ} (hse : 0 < se) (hce : 0 < ce)
    (hsc : se ^ 2 + ce ^ 2 = 1) (hx : x * se = 1 - ce) (hcg1 : cg ≤ 1) (hcg : ce ≤ cg)
    (hsg : 0 ≤ sg) (hd : ce * cg + se * sg ≤ 1) (hp0 : 0 ≤ p1) (hp1 : p1 ≤ 1)
    (hp2 : 0 ≤ p0 * se + p1 * ce)
    (hgt : 1 < (x - p0) * sg + (1 - p1) * cg) :
    p1 ≤ 1 - ce ∧ p0 ^ 2 + p1 ^ 2 ≤ x ^ 2 := by
  set X := x - p0 with hX
  set Yv := 1 - p1 with hYv
  set m := X / se with hm
  set l := Yv - X * ce / se with hl
  have hmse : m * se = X := by rw [hm]; field_simp
  have hA : l + m * ce = Yv := by rw [hl, hm]; field_simp; ring
  have hB : l * ce + m = X * se + Yv * ce := by
    rw [hl, hm]; field_simp; linear_combination (-X) * hsc
  have hf : l * cg + m * (ce * cg + se * sg) = X * sg + Yv * cg := by
    rw [hl, hm]; field_simp; ring
  have hB1 : X * se + Yv * ce ≤ 1 := by
    have : X * se + Yv * ce = 1 - (p0 * se + p1 * ce) := by rw [hX, hYv]; linear_combination hx
    linarith
  have hYv0 : 0 ≤ Yv := by rw [hYv]; linarith
  have hYv1 : Yv ≤ 1 := by rw [hYv]; linarith
  have hm0 : 0 ≤ m := by
    rw [hm]
    refine div_nonneg ?_ hse.le
    by_contra hneg
    push Not at hneg
    have e1 : X * sg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hsg
    have e2 : Yv * cg ≤ Yv * 1 := mul_le_mul_of_nonneg_left hcg1 hYv0
    linarith
  have hl0 : 0 ≤ l := by
    by_contra hneg
    push Not at hneg
    have e1 : l * cg ≤ l * ce := mul_le_mul_of_nonpos_left hcg hneg.le
    have e2 : m * (ce * cg + se * sg) ≤ m * 1 := mul_le_mul_of_nonneg_left hd hm0
    linarith
  have hlm : 1 < l + m := by
    have e1 : l * cg ≤ l * 1 := mul_le_mul_of_nonneg_left hcg1 hl0
    have e2 : m * (ce * cg + se * sg) ≤ m * 1 := mul_le_mul_of_nonneg_left hd hm0
    linarith
  have hce1 : ce ≤ 1 := by nlinarith
  constructor
  · have e1 : 0 ≤ l * (1 - ce) := mul_nonneg hl0 (by linarith)
    have e2 : 0 ≤ ce * (l + m - 1) := mul_nonneg hce.le (by linarith)
    have : Yv ≥ ce := by rw [← hA]; nlinarith
    rw [hYv] at this
    linarith
  · have hp0' : p0 = x - m * se := by rw [hmse, hX]; ring
    have hp1' : p1 = 1 - (l + m * ce) := by rw [hA, hYv]; ring
    have key : p0 ^ 2 + p1 ^ 2 =
        x ^ 2 + 1 - 2 * (l + m) + l * (l + m * ce) + m * (l * ce + m) := by
      rw [hp0', hp1']
      linear_combination (-2 * m) * hx + m ^ 2 * hsc
    have e1 : l * (l + m * ce) ≤ l * 1 := mul_le_mul_of_nonneg_left (by rw [hA]; exact hYv1) hl0
    have e2 : m * (l * ce + m) ≤ m * 1 := mul_le_mul_of_nonneg_left (by rw [hB]; exact hB1) hm0
    rw [key]
    linarith

/-- **(19.18)**: `p ∈ R_ε ⇒ |p| ≤ x` and `p₂ ≤ 1 − cos ε`. -/
theorem fillet_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {p : ℝ²} (hp : p ∈ Rcut ε) :
    p 1 ≤ 1 - cos ε ∧ p 0 ^ 2 + p 1 ^ 2 ≤ tan (ε / 2) ^ 2 := by
  obtain ⟨⟨hp0, hp1, hp2, -⟩, γ, hγ, hgt⟩ := hp
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  rw [inner_sub_left, inner_Cpt, inner_nv] at hgt
  rw [inner_nv] at hp2
  have hcg : cos ε ≤ cos γ :=
    cos_le_cos_of_nonneg_of_le_pi hγ.1 (by linarith [pi_pos]) hγ.2
  have hsg : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, pi_pos])
  have hd : cos ε * cos γ + sin ε * sin γ ≤ 1 := by rw [← cos_sub]; exact cos_le_one _
  exact fillet_core hse hce (sin_sq_add_cos_sq ε) (tan_half_mul_sin h0 h1) (cos_le_one γ) hcg
    hsg hd hp0 hp1 hp2 (by linarith)

/-- Points of `R_ε` have every projection at least `−x`. -/
theorem neg_le_inner_of_Rcut {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {p : ℝ²} (hp : p ∈ Rcut ε)
    (γ : ℝ) : -tan (ε / 2) ≤ ⟪p, nv γ⟫ := by
  have hb := (fillet_bounds h0 h1 hp).2
  have hx := tan_half_pos h0 h1
  rw [inner_nv]
  have hv : (p 0 * sin γ + p 1 * cos γ) ^ 2 ≤ tan (ε / 2) ^ 2 := by
    have e : (p 0 * sin γ + p 1 * cos γ) ^ 2 + (p 0 * cos γ - p 1 * sin γ) ^ 2 =
        p 0 ^ 2 + p 1 ^ 2 := by linear_combination (p 0 ^ 2 + p 1 ^ 2) * sin_sq_add_cos_sq γ
    nlinarith [sq_nonneg (p 0 * cos γ - p 1 * sin γ)]
  nlinarith

/-! ## The clearance and Lemma 19.7.3 -/

section Clearance

variable {θ ε : ℝ} {S : Set ℝ²}

/-- The point `Y` is behind every earlier outer `β`-wall: `o(t) ≥ 0` for `0 ≤ t ≤ ω`. -/
theorem oS_nonneg (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (_hε1 : ε < π / 2)
    (hF : Frame θ ε S) {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) : 0 ≤ oS θ ε S t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ1
  obtain ⟨Q, hQ, hQe⟩ := exists_supportFn_eq hF.compact hF.nonempty (be (θ - ε))
  have h := sin_mul_inner_nv Q (-(θ - ε)) (-t) ε
  rw [u_be_eq_nv] at hQe
  rw [show ε - -(θ - ε) = θ by ring, hQe, show ε - -t = t + ε by ring] at h
  have hQε := (hF.exit hQ).1
  have e1 : 0 ≤ sin (-t - -(θ - ε)) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hbt : ⟪Q, nv (-t)⟫ ≤ bS S t := by rw [← u_be_eq_nv]; exact le_supportFn hF.compact hQ _
  have key : sin θ * oS θ ε S t ≥ 0 := by
    have : sin θ * oS θ ε S t = sin θ * bS S t - supportFn S (be (θ - ε)) * sin (t + ε) := by
      simp only [oS, rOm, bS]; field_simp
    rw [this]
    nlinarith [mul_nonneg e1 hQε, mul_le_mul_of_nonneg_left hbt hs.le]
  exact (mul_nonneg_iff_of_pos_left hs).1 key

/-- `h = r_ω sin ε ≤ 1`. -/
theorem h_le_one (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hF : Frame θ ε S) : rOm θ ε S * sin ε ≤ 1 := by
  have := oS_nonneg hθ0 hθ1 hε0 hε1 hF (t := 0) ⟨le_rfl, by linarith⟩
  rw [oS, hF.bS_zero, zero_add] at this
  linarith

/-- **Lemma 19.7.3**, second bound: `o(t) ≤ (1 − h) sin(ω − t)/sin ω` for `0 ≤ t ≤ ω`. -/
theorem lem1973b (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hF : Frame θ ε S) {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) :
    oS θ ε S t ≤ (1 - rOm θ ε S * sin ε) * sin (θ - ε - t) / sin (θ - ε) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ1
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hbω : rOm θ ε S * sin θ = bS S (θ - ε) := by rw [rOm]; field_simp
  have hb : bS S t ≤ rOm θ ε S * sin (t + ε) +
      (1 - rOm θ ε S * sin ε) * sin (θ - ε - t) / sin (θ - ε) := by
    rw [bS, supportFn_le_iff hF.compact hF.nonempty]
    intro r hr
    have h := sin_mul_inner_nv (r - Ypt θ ε S) (-(θ - ε)) (-t) 0
    rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_Ypt, inner_Ypt, inner_Ypt,
      inner_nv_zero, show ε - -(θ - ε) = θ by ring, hbω, show (0 : ℝ) - -(θ - ε) = θ - ε by ring,
      show (0 : ℝ) - -t = t by ring, show -t - -(θ - ε) = θ - ε - t by ring, sub_zero,
      show ε - -t = t + ε by ring] at h
    have hr1 : ⟪r, nv (-(θ - ε))⟫ ≤ bS S (θ - ε) := by
      rw [← u_be_eq_nv]; exact le_supportFn hF.compact hr _
    have hr2 := (hF.strip hr).2
    have e1 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    have e2 : 0 ≤ sin (θ - ε - t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
    have : sin (θ - ε) * (⟪r, nv (-t)⟫ - rOm θ ε S * sin (t + ε)) ≤
        sin (θ - ε - t) * (1 - rOm θ ε S * sin ε) := by
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hr1 e1, mul_le_mul_of_nonneg_left hr2 e2]
    rw [u_be_eq_nv]
    have h3 : ⟪r, nv (-t)⟫ - rOm θ ε S * sin (t + ε) ≤
        (1 - rOm θ ε S * sin ε) * sin (θ - ε - t) / sin (θ - ε) := by
      rw [le_div_iff₀ hsω]; linarith
    linarith
  rw [oS]
  linarith

/-- **Lemma 19.7.3**, first bound: if `U ≠ ∅`, some new time `ω < t ≤ θ` has
`b(ω) sin t > (1 − x) sin ω`, i.e. `r_ω sin t > (1 − x) sin ω / s`. -/
theorem lem1973a (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hF : Frame θ ε S) (hU : (Uset θ ε S).Nonempty) :
    ∃ t ∈ Ioc (θ - ε) θ, (1 - tan (ε / 2)) * sin (θ - ε) < bS S (θ - ε) * sin t := by
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨p, hpU⟩ := hU
  have hpR := Uset_subset_Rcut hF hpU
  obtain ⟨-, t, ht, -, h2⟩ := hpU
  refine ⟨t, ht, ?_⟩
  have hv := neg_le_inner_of_Rcut hε0 hε1 hpR (-t)
  rw [← u_be_eq_nv] at hv
  rw [inner_Ypr_be] at h2
  have : 1 - tan (ε / 2) < bS S (θ - ε) * sin t / sin (θ - ε) := by linarith
  rw [lt_div_iff₀ hsω] at this
  linarith

end Clearance

end AngledSofa.Obtuse.PatternI.T1974
