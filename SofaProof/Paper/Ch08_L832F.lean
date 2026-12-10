import SofaProof.Paper.Ch09_P961
import SofaProof.Paper.Ch11PartialArea

/-!
# Lemma 8.3.2 (Area in support data), in full

**Lemma 8.3.2 (Area in support data).** Let `K` be an ω-cap, `0 < ω ≤ θ ≤ π/2`, or a grounded
cap (Definition 4.1.2) with `ω = θ > π/2`. Put `ε = θ − ω` and `k = cot θ`. Then

  `|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) dt + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`,

with `a = h_K ∘ α = Acute.suppA θ K`, `b = h_K ∘ β = Acute.suppB K` on `[0, ω]`. Here `a'`, `b'`
are the derivatives, which exist almost everywhere (`a`, `b` are Lipschitz, Corollary 2.3.3),
and `k = cos θ / sin θ`.

Conventions. An ω-cap is `Acute.IsCapθ θ ω K` (Definition 5.3.1). A cap for `θ > π/2` is
`Obtuse.IsCapI θ K` (Definition 4.1.2) and grounded is `Obtuse.IsGrounded K`. The paper's
standing range of the hallway angle is `0 < θ < π`; so the obtuse case is `π/2 < θ < π`.

The earlier declarations covered only parts: `Acute.IsCapθ.volume_toReal_eq` (`ω = θ < π/2`),
`Acute.lemma832_partial` (`ω < θ < π/2`), and `prop961_area` (any `0 < θ < π`, given the two
side gaps). This file proves the full printed statement.

* `lemma832_full`: `ω = θ`, `0 < θ ≤ π/2` (the right angle included), from `prop961_area` and the
  side gaps `prop961_gaps_capθ` (Lemma 5.3.2);
* `lemma832F_partial`: `0 < ω < θ ≤ π/2` (the right angle included), the four-gap argument of
  `Acute.lemma832_partial`;
* `lemma832_grounded`: grounded caps, `π/2 < θ < π`, `ω = θ`, from `prop961_area` and the side
  gaps of a grounded obtuse cap (`Obtuse.PatternI.capI_gapR`, `capI_gapL`);
* `lemma832_acute`: the ω-cap case `0 < ω ≤ θ ≤ π/2`, with the term `tan(ε/2)`;
* `lemma832`: **Lemma 8.3.2** as printed, both cases in one statement.

## Proof (as printed)

On the two moving arcs of normals Lemma 8.3.1 gives the integral. On every intervening gap the
contact point is constant, so the gap contributes `−½[h h']`: each side gap (length `π − θ`)
gives `k H²/2` with `H = a(0)` or `b(ω)`; for `ε > 0` the upper gap gives `tan(ε/2)` and the
lower gap gives `0`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology
open AngledSofa.Acute
open scoped RealInnerProductSpace Interval

variable {θ ω : ℝ} {K : Set ℝ²}

/-- **Lemma 8.3.2** for a full turn of an acute or right-angled hallway, `ω = θ`,
`0 < θ ≤ π/2`: `|K| = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²)`. -/
theorem lemma832_full (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K θ ^ 2) := by
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := prop961_gaps_capθ hθ0 hθ1 hK
  exact prop961_area hθ0 (by linarith [pi_pos]) hK.isCompact hK.convex hK.nonempty hX hY

/-- **Lemma 8.3.2** for a grounded cap (Definition 4.1.2) of an obtuse hallway, `ω = θ`,
`π/2 < θ < π`: `|K| = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²)`. -/
theorem lemma832_grounded (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : Obtuse.IsCapI θ K)
    (hg : Obtuse.IsGrounded K) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K θ ^ 2) := by
  obtain ⟨X, hX⟩ := Obtuse.PatternI.capI_gapR hθ1 hθ2 hK hg
  obtain ⟨Y, hY⟩ := Obtuse.PatternI.capI_gapL hθ1 hθ2 hK hg
  exact prop961_area (by linarith [pi_pos]) hθ2 hK.isCompact hK.convex hK.nonempty hX hY

/-- **Lemma 8.3.2** for a partial turn, `0 < ω < θ ≤ π/2` (the right angle `θ = π/2` included):
`|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`. The proof is that of
`Acute.lemma832_partial` (which assumes `θ < π/2`); it never uses `cos θ ≠ 0`. -/
theorem lemma832F_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ ω K) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K ω ^ 2) + FnP.ZP θ ω := by
  have hs : Setup θ ω := ⟨hω0.trans hωθ, hθ1, hω0, hωθ.le⟩
  have hsθ : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (hω0.trans hωθ) (by linarith [pi_pos])).ne'
  have hsε : sin (θ - ω) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  have hZ := FnP.ZP_mul (θ := θ) (ω := ω) hsε
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hpi := pi_pos
  have hV := volumeReal_eq_integral_sq_sub_sq_of_convex hKc hK.convex hne (al θ 0)
  set F : ℝ → ℝ := fun t => supportFn K t ^ 2 - edgeMax K t ^ 2 with hF
  have hi : ∀ x y : ℝ, IntervalIntegrable F volume x y :=
    fun x y => (((continuous_supportFn hKc hne).pow 2).intervalIntegrable x y).sub
      (intervalIntegrable_edgeMax_sq hKc hne x y)
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (al θ ω))
    (hi (al θ ω) (π / 2))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (π / 2))
    (hi (π / 2) (be ω))
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (be ω))
    (hi (be ω) (al θ ω + π))
  have s4 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (al θ ω + π))
    (hi (al θ ω + π) (3 * π / 2))
  have s5 := intervalIntegral.integral_add_adjacent_intervals (hi (al θ 0) (3 * π / 2))
    (hi (3 * π / 2) (al θ 0 + 2 * π))
  -- the upper gap
  have hZu : ⟪capZ θ ω, u (al θ ω)⟫ = 1 := by rw [inner_capZ_u_al]; exact hZ
  have hZt : ⟪capZ θ ω, u (π / 2)⟫ = 1 := by rw [inner_u_pi_div_two]; simp [capZ]
  have hGu := integral_sq_sub_sq_of_eq_inner hKc hne (p := capZ θ ω) (a := al θ ω) (b := π / 2)
    (by simp only [al]; linarith) fun t ht =>
      supportFn_eq_inner_of_gap hKc hne (hK.capZ_mem hs hωθ) (by simp only [al]; linarith)
        (by simp only [al]; linarith) (by rw [hK.supp_end, hZu]) (by rw [hK.supp_top, hZt]) ht
  -- the left gap
  have hLb := inner_cornerL_u_be θ ω K hsθ
  have hLe : ⟪cornerL θ ω K, u (al θ ω + π)⟫ = 0 := by
    rw [inner_u_add_pi, inner_cornerL_u_al, neg_zero]
  have hGl := integral_sq_sub_sq_of_eq_inner hKc hne (p := cornerL θ ω K) (a := be ω)
    (b := al θ ω + π) (by simp only [al, be]; linarith) fun t ht =>
      supportFn_eq_inner_of_gap hKc hne (hK.cornerL_mem hs) (by simp only [al, be]; linarith)
        (by simp only [al, be]; linarith) hLb.symm (by rw [hK.supp_end_pi, hLe]) ht
  -- the lower gap
  have hGo := integral_sq_sub_sq_of_eq_inner hKc hne (p := 0) (a := al θ ω + π)
    (b := 3 * π / 2) (by simp only [al]; linarith) fun t ht =>
      supportFn_eq_inner_of_gap hKc hne (hK.zero_mem hs hωθ) (by simp only [al]; linarith)
        (by simp only [al]; linarith) (by rw [hK.supp_end_pi, inner_zero_left])
        (by rw [hK.supp_floor, inner_zero_left]) ht
  -- the right gap
  have hRa : ⟪cornerR θ K, u (al θ 0)⟫ = supportFn K (al θ 0) := by
    rw [inner_cornerR_u_al, cornerR_zero, sub_zero]; field_simp
  have hRf : ⟪cornerR θ K, u (3 * π / 2)⟫ = 0 := by
    rw [inner_u_three_pi_div_two, cornerR_one, neg_zero]
  have hGr := integral_sq_sub_sq_of_eq_inner hKc hne (p := cornerR θ K) (a := 3 * π / 2)
    (b := al θ 0 + 2 * π) (by simp only [al]; linarith) fun t ht =>
      supportFn_eq_inner_of_gap hKc hne (hK.cornerR_mem hs) (by simp only [al]; linarith)
        (by simp only [al]; linarith) (by rw [hK.supp_floor, hRf])
        (by rw [supportFn_add_two_pi, u_add_two_pi, hRa]) ht
  -- the values of the four gap terms
  have vu : ⟪capZ θ ω, u (al θ ω)⟫ * ⟪capZ θ ω, v (al θ ω)⟫ -
      ⟪capZ θ ω, u (π / 2)⟫ * ⟪capZ θ ω, v (π / 2)⟫ = 2 * FnP.ZP θ ω := by
    rw [hZu, hZt]
    have e1 : ⟪capZ θ ω, v (al θ ω)⟫ = -(FnP.ZP θ ω * cos (θ - ω)) + sin (θ - ω) := by
      rw [inner_eq, v_al_zero, v_al_one]; simp [capZ]
    have e2 : ⟪capZ θ ω, v (π / 2)⟫ = -FnP.ZP θ ω := by
      rw [inner_eq, v_coord_zero, v_coord_one]; simp [capZ]
    rw [e1, e2]
    have hsc := sin_sq_add_cos_sq (θ - ω)
    have key : (FnP.ZP θ ω + FnP.ZP θ ω * cos (θ - ω) - sin (θ - ω)) * sin (θ - ω) = 0 := by
      linear_combination (1 + cos (θ - ω)) * hZ - hsc
    have := (mul_eq_zero.1 key).resolve_right hsε
    linarith
  have vl : ⟪cornerL θ ω K, u (be ω)⟫ * ⟪cornerL θ ω K, v (be ω)⟫ -
      ⟪cornerL θ ω K, u (al θ ω + π)⟫ * ⟪cornerL θ ω K, v (al θ ω + π)⟫ =
        cos θ / sin θ * supportFn K (be ω) ^ 2 := by
    have hd := inner_u_decomp_at (cornerL θ ω K) (al θ ω + π) (be ω)
    rw [show al θ ω + π - be ω = π - θ by simp only [al, be]; ring, cos_pi_sub, sin_pi_sub,
      hLe, hLb] at hd
    rw [hLe, hLb]
    have : ⟪cornerL θ ω K, v (be ω)⟫ = cos θ / sin θ * supportFn K (be ω) := by
      field_simp; linarith
    rw [this]; ring
  have vr : ⟪cornerR θ K, u (3 * π / 2)⟫ * ⟪cornerR θ K, v (3 * π / 2)⟫ -
      ⟪cornerR θ K, u (al θ 0 + 2 * π)⟫ * ⟪cornerR θ K, v (al θ 0 + 2 * π)⟫ =
        cos θ / sin θ * supportFn K (al θ 0) ^ 2 := by
    rw [hRf, u_add_two_pi, hRa]
    have : ⟪cornerR θ K, v (al θ 0 + 2 * π)⟫ = -(cos θ / sin θ * supportFn K (al θ 0)) := by
      rw [inner_eq, v_coord_zero, v_coord_one, sin_add_two_pi, cos_add_two_pi, cornerR_zero,
        cornerR_one, sin_al, sub_zero]
      ring
    rw [this]; ring
  have vo : ⟪(0 : ℝ²), u (al θ ω + π)⟫ * ⟪(0 : ℝ²), v (al θ ω + π)⟫ -
      ⟪(0 : ℝ²), u (3 * π / 2)⟫ * ⟪(0 : ℝ²), v (3 * π / 2)⟫ = 0 := by
    simp only [inner_zero_left]; ring
  -- the two arcs
  have hA : ∫ t in (al θ 0)..(al θ ω), F t =
      ∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (π / 2 - θ) (a := 0) (b := ω)
    rw [show (0 : ℝ) + (π / 2 - θ) = al θ 0 by simp [al], show ω + (π / 2 - θ) = al θ ω from rfl]
      at this
    rw [← this]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂volume, deriv (suppA θ K) t = edgeMax K (al θ t) :=
      ae_deriv_supportFn_add hKc hne (π / 2 - θ)
    filter_upwards [h1] with t ht _
    rw [ht]; rfl
  have hB : ∫ t in (π / 2)..(be ω), F t =
      ∫ t in (0 : ℝ)..ω, (suppB K t ^ 2 - deriv (suppB K) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (π / 2) (a := 0) (b := ω)
    rw [zero_add] at this
    rw [show be ω = ω + π / 2 from rfl, ← this]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂volume, deriv (suppB K) t = edgeMax K (be t) :=
      ae_deriv_supportFn_add hKc hne (π / 2)
    filter_upwards [h1] with t ht _
    rw [ht]; rfl
  -- integrability on `[0, ω]`
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb'⟩ := lipschitzWith_suppB hKc hne
  have hca := hLa.continuous
  have hcb := hLb'.continuous
  have hda : ∀ t ∈ Icc (0 : ℝ) ω, |deriv (suppA θ K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLa
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc (0 : ℝ) ω, |deriv (suppB K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLb'
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hz : ∀ t ∈ Icc (0 : ℝ) ω, |(fun _ : ℝ => (0 : ℝ)) t| ≤ La + Lb := fun t _ => by
    simp only [abs_zero]; positivity
  have hIa : IntervalIntegrable (fun t => suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le (fun p : ℝ × ℝ × ℝ × ℝ => suppA θ K p.1 ^ 2 - p.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hIb : IntervalIntegrable (fun t => suppB K t ^ 2 - deriv (suppB K) t ^ 2) volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le (fun p : ℝ × ℝ × ℝ × ℝ => suppB K p.1 ^ 2 - p.2.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hsum := intervalIntegral.integral_add hIa hIb
  rw [Measure.real] at hV
  rw [hV, ← s5, ← s4, ← s3, ← s2, ← s1, hA, hB, hGu, hGl, hGo, hGr, vu, vl, vo, vr]
  have e : ∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
      suppB K t ^ 2 - deriv (suppB K) t ^ 2) =
      ∫ t in (0 : ℝ)..ω, ((suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2) +
        (suppB K t ^ 2 - deriv (suppB K) t ^ 2)) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [e, hsum]
  simp only [suppA, suppB]
  ring


/-- **Lemma 8.3.2**, the ω-cap case: for an ω-cap `K`, `0 < ω ≤ θ ≤ π/2`, `ε = θ − ω`,
`|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`. -/
theorem lemma832_acute (hω0 : 0 < ω) (hωθ : ω ≤ θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ ω K) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K ω ^ 2) + tan ((θ - ω) / 2) := by
  rcases hωθ.lt_or_eq with hlt | heq
  · exact lemma832F_partial hω0 hlt hθ1 hK
  · subst heq
    rw [sub_self, zero_div, tan_zero, add_zero]
    exact lemma832_full hω0 hθ1 hK

/-- **Lemma 8.3.2 (Area in support data)**, as printed. Let `K` be an ω-cap with
`0 < ω ≤ θ ≤ π/2`, or a grounded cap (Definition 4.1.2) with `ω = θ > π/2` (and `θ < π`, the
standing range). Put `ε = θ − ω` and `k = cot θ`. Then
`|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) dt + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`. -/
theorem lemma832
    (hK : (0 < ω ∧ ω ≤ θ ∧ θ ≤ π / 2 ∧ IsCapθ θ ω K) ∨
      (ω = θ ∧ π / 2 < θ ∧ θ < π ∧ Obtuse.IsCapI θ K ∧ Obtuse.IsGrounded K)) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K ω ^ 2) + tan ((θ - ω) / 2) := by
  rcases hK with ⟨hω0, hωθ, hθ1, hK⟩ | ⟨rfl, hθ1, hθ2, hK, hg⟩
  · exact lemma832_acute hω0 hωθ hθ1 hK
  · rw [sub_self, zero_div, tan_zero, add_zero]
    exact lemma832_grounded hθ1 hθ2 hK hg

end AngledSofa.Paper
