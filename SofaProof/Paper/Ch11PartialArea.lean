import SofaProof.Acute.OnePhaseBound
import SofaProof.Paper.Ch11PartialFunctional

/-!
# The area of an ω-cap in support data for a partial turn (Lemma 8.3.2, `ω < θ`)

`SofaProof/Acute/SupportArea.lean` proves Lemma 8.3.2 for a full turn. Here
`0 < ω < θ < π/2`, `ε = θ − ω`, and **Lemma 8.3.2** reads

  `|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) dt + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`

(`lemma832_partial`). Over one period of normals starting at `α(0)` the two moving arcs
`α([0, ω])` and `β([0, ω])` are separated by four gaps, on each of which the support function is
that of a single point of `K` (`supportFn_eq_inner_of_gap`, a consequence of sublinearity):

* `[α(ω), π/2]` (length `ε`): the corner `Z = (tan(ε/2), 1)` (`capZ`, `IsCapθ.capZ_mem`),
  contributing `tan(ε/2)`;
* `[β(ω), α(ω) + π]` (length `π − θ`): `V_L`, contributing `(k/2) b(ω)²`;
* `[α(ω) + π, 3π/2]` (length `ε`): the origin (Lemma 5.3.2(b)), contributing `0`;
* `[3π/2, α(0) + 2π]` (length `π − θ`): `V_R`, contributing `(k/2) a(0)²`.

With `J(q_K)` in support data (`curveJ_innerC_eq_partial`) this identifies `Q_ω(K)` with the
functional (8.5) of the partial turn (`Qone_eq_PhiP`), so that the partial-turn identity of
Theorem 8.4.5(a) gives `Q_ω(K) ≤ Q*_I(θ, ω)` (`qone_le_QstarI`), which is
Theorem 11.4.1(a).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace Interval

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## Two facts about support functions -/

/-- `sin(b − a) u_φ = sin(b − φ) u_a + sin(φ − a) u_b`, tested against `p`. -/
theorem inner_u_sin_comb (p : ℝ²) (a b φ : ℝ) :
    sin (b - a) * ⟪p, u φ⟫ = sin (b - φ) * ⟪p, u a⟫ + sin (φ - a) * ⟪p, u b⟫ := by
  simp only [inner_eq, u_coord_zero, u_coord_one, sin_sub]
  ring

/-- If a point `p ∈ K` attains the support of `K` at both ends of an arc of length `< π`, it
attains it on the whole arc (sublinearity of the support function). -/
theorem supportFn_eq_inner_of_gap (hKc : IsCompact K) (hne : K.Nonempty) {p : ℝ²} (hp : p ∈ K)
    {a b : ℝ} (hab : a ≤ b) (hba : b - a < π) (ha : supportFn K a = ⟪p, u a⟫)
    (hb : supportFn K b = ⟪p, u b⟫) {φ : ℝ} (hφ : φ ∈ Icc a b) :
    supportFn K φ = ⟪p, u φ⟫ := by
  rcases hab.eq_or_lt with h | h
  · have : φ = a := le_antisymm (h ▸ hφ.2) hφ.1
    rw [this, ha]
  refine le_antisymm ?_ (le_supportFn hKc hp φ)
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hba
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2])
    (by linarith [hφ.1])
  have h2 : 0 ≤ sin (φ - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
    (by linarith [hφ.2])
  refine (supportFn_le_iff hKc hne φ _).2 fun q hq => ?_
  have eq := inner_u_sin_comb q a b φ
  have ep := inner_u_sin_comb p a b φ
  have qa := le_supportFn hKc hq a
  have qb := le_supportFn hKc hq b
  rw [ha] at qa
  rw [hb] at qb
  have : sin (b - a) * ⟪q, u φ⟫ ≤ sin (b - a) * ⟪p, u φ⟫ := by
    rw [eq, ep]
    nlinarith [mul_le_mul_of_nonneg_left qa h1, mul_le_mul_of_nonneg_left qb h2]
  exact le_of_mul_le_mul_left this hs

/-- On an arc where `h_K = p · u`, `∫ (h_K² − (e⁺_K)²) = [−(p · u)(p · v)]`. -/
theorem integral_sq_sub_sq_of_eq_inner (hKc : IsCompact K) (hne : K.Nonempty) {p : ℝ²}
    {a b : ℝ} (hab : a ≤ b) (heq : ∀ t ∈ Icc a b, supportFn K t = ⟪p, u t⟫) :
    ∫ t in a..b, (supportFn K t ^ 2 - edgeMax K t ^ 2) =
      ⟪p, u a⟫ * ⟪p, v a⟫ - ⟪p, u b⟫ * ⟪p, v b⟫ := by
  have hiu : ∀ t, ⟪p, u t⟫ = p 0 * cos t + p 1 * sin t := fun t => by
    rw [inner_eq, u_coord_zero, u_coord_one]
  have hiv : ∀ t, ⟪p, v t⟫ = -(p 0 * sin t) + p 1 * cos t := fun t => by
    rw [inner_eq, v_coord_zero, v_coord_one]; ring
  have hae : ∀ᵐ t ∂volume, t ∈ Ι a b →
      supportFn K t ^ 2 - edgeMax K t ^ 2 =
        (p 0 * cos t + p 1 * sin t) ^ 2 - (-(p 0 * sin t) + p 1 * cos t) ^ 2 := by
    have hb : ∀ᵐ t ∂volume, t ∉ ({b} : Set ℝ) := (Set.countable_singleton b).ae_notMem volume
    filter_upwards [ae_deriv_supportFn hKc hne, hb] with t hdt htb ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using htb)⟩
    have hev : supportFn K =ᶠ[𝓝 t] fun s => p 0 * cos s + p 1 * sin s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht'.1 ht'.2)
        fun s hs => by rw [heq s (Ioo_subset_Icc_self hs), hiu]
    have hder : HasDerivAt (supportFn K) (-(p 0 * sin t) + p 1 * cos t) t :=
      ((((hasDerivAt_cos t).const_mul (p 0)).add ((hasDerivAt_sin t).const_mul (p 1))).congr_of_eventuallyEq
        hev).congr_deriv (by ring)
    rw [← hdt, hder.deriv, heq t (Ioo_subset_Icc_self ht'), hiu]
  rw [intervalIntegral.integral_congr_ae hae]
  have hd : ∀ t ∈ uIcc a b, HasDerivAt
      (fun t => -((p 0 * cos t + p 1 * sin t) * (-(p 0 * sin t) + p 1 * cos t)))
      ((p 0 * cos t + p 1 * sin t) ^ 2 - (-(p 0 * sin t) + p 1 * cos t) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_cos t).const_mul (p 0)).add ((hasDerivAt_sin t).const_mul (p 1))
    have h2 := (((hasDerivAt_sin t).const_mul (p 0)).neg).add ((hasDerivAt_cos t).const_mul (p 1))
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop), hiu, hiu, hiv, hiv]
  ring

/-! ## The corner `Z` of the top -/

/-- `Z = (tan(ε/2), 1)`, the corner of `P` between the top and the end line `ℓ`. -/
def capZ (θ ω : ℝ) : ℝ² := !₂[FnP.ZP θ ω, 1]

theorem inner_capZ_u_al (θ ω t : ℝ) :
    ⟪capZ θ ω, u (al θ t)⟫ = FnP.ZP θ ω * sin (θ - t) + cos (θ - t) := by
  rw [inner_u_al]; simp [capZ]

theorem inner_capZ_u_be (θ ω t : ℝ) :
    ⟪capZ θ ω, u (be t)⟫ = -(FnP.ZP θ ω * sin t) + cos t := by
  rw [inner_u_be]; simp [capZ]

/-- For a partial turn the corner `Z` belongs to every ω-cap. -/
theorem IsCapθ.capZ_mem (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    capZ θ ω ∈ K := by
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hZ := FnP.ZP_mul (θ := θ) (ω := ω) hsε.ne'
  have hKc := hK.isCompact
  have hne := hK.nonempty
  refine hK.mem_of_fan_of_J ⟨by simp [capZ], ?_⟩ fun φ hφ => ?_
  · rw [inner_capZ_u_al]; linarith
  rcases hφ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- the α-normals: compare with a point on the end line
    obtain ⟨p, hp, hp1⟩ := exists_supportFn_eq hKc hne (al θ ω)
    rw [hK.supp_end, inner_u_al] at hp1
    have hp2 : p 1 ≤ 1 := (hK.subset_Pθ hp).1.2
    refine le_trans ?_ (hK.inner_le hp _)
    rw [inner_capZ_u_al, inner_u_al]
    have hst : sin (t - ω) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2])
      (by linarith [ht.1, hs.ω_le_pi_div_two, pi_pos])
    have key : sin (θ - ω) * ((FnP.ZP θ ω - p 0) * sin (θ - t) + (1 - p 1) * cos (θ - t)) =
        (1 - p 1) * sin (t - ω) := by
      have e2 : sin (t - ω) = sin (θ - ω) * cos (θ - t) - cos (θ - ω) * sin (θ - t) := by
        rw [← sin_sub]; ring_nf
      linear_combination (sin (θ - t)) * hZ - sin (θ - t) * hp1 - (1 - p 1) * e2
    have : (FnP.ZP θ ω - p 0) * sin (θ - t) + (1 - p 1) * cos (θ - t) ≤ 0 := by
      have h0 : sin (θ - ω) * ((FnP.ZP θ ω - p 0) * sin (θ - t) + (1 - p 1) * cos (θ - t)) ≤ 0 :=
        by rw [key]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hst
      by_contra hc
      push Not at hc
      linarith [mul_pos hsε hc]
    linarith
  · -- the β-normals: compare with a point on the top
    obtain ⟨q, hq, hq1⟩ := exists_supportFn_eq hKc hne (π / 2)
    rw [hK.supp_top, inner_u_pi_div_two] at hq1
    have hqP := (hK.subset_Pθ hq).2.2
    rw [inner_u_al, hq1] at hqP
    have hq0 : q 0 ≤ FnP.ZP θ ω := by
      have : q 0 * sin (θ - ω) ≤ FnP.ZP θ ω * sin (θ - ω) := by linarith
      exact le_of_mul_le_mul_right this hsε
    refine le_trans ?_ (hK.inner_le hq _)
    rw [inner_capZ_u_be, inner_u_be, hq1]
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2, hs.ω_le_pi_div_two, pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right hq0 hst]

/-- `V_L · u_{β(ω)} = h_K(β(ω))`. -/
theorem inner_cornerL_u_be (θ ω : ℝ) (K : Set ℝ²) (hs : sin θ ≠ 0) :
    ⟪cornerL θ ω K, u (be ω)⟫ = supportFn K (be ω) := by
  rw [cornerL, inner_mirrorθ_u', show al θ ω + π / 2 - be ω = al θ 0 by simp only [al, be]; ring,
    inner_cornerR_u_al, cornerR_zero, sub_zero, supportFn_mirrorθ,
    show al θ ω + π / 2 - al θ 0 = be ω by simp only [al, be]; ring]
  field_simp

/-! ## Lemma 8.3.2 for a partial turn -/

/-- **Lemma 8.3.2** (partial turn, `0 < ω < θ < π/2`, `ε = θ − ω`): with `a = h_K ∘ α`,
`b = h_K ∘ β` on `[0, ω]`,
`|K| = ½ ∫_0^ω (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`. -/
theorem lemma832_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K ω ^ 2) + FnP.ZP θ ω := by
  have hs : Setup θ ω := ⟨hω0.trans hωθ, hθ1.le, hω0, hωθ.le⟩
  obtain ⟨hsθ, hcθ, hsε⟩ := FnP.trig_ne hω0 hωθ hθ1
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

/-! ## `Q_ω(K)` in support data -/

/-- `J(q_K|[0, ω]) = ½ ∫_0^ω q × q'` in support data. -/
theorem curveJ_innerC_eq_partial (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hKc : IsCompact K)
    (hne : K.Nonempty) (ω : ℝ) :
    curveJ (innerC θ K) 0 ω = (1 / 2) * ∫ t in (0 : ℝ)..ω,
      Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  unfold curveJ
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hLa.ae_differentiableAt, hLb.ae_differentiableAt] with t hta htb _
  exact cross_innerC_deriv hs hc hta htb

/-- **`Q_ω(K) = Φ(a, b)`** for a partial turn: the functional `Q_ω(K) = |K| − J(q_K|[0, ω])`
is the functional (8.5) of the support data (Section 8.3, `ω < θ`). -/
theorem Qone_eq_PhiP (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K) :
    Qone θ ω K = FnP.PhiP θ ω (suppA θ K) (suppB K) := by
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have hca := hLa.continuous
  have hcb := hLb.continuous
  have hda : ∀ t ∈ Icc (0 : ℝ) ω, |deriv (suppA θ K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLa
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc (0 : ℝ) ω, |deriv (suppB K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hz : ∀ t ∈ Icc (0 : ℝ) ω, |(fun _ : ℝ => (0 : ℝ)) t| ≤ La + Lb := fun t _ => by
    simp only [abs_zero]; positivity
  have hI1 : IntervalIntegrable (fun t => suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
      suppB K t ^ 2 - deriv (suppB K) t ^ 2) volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => suppA θ K p.1 ^ 2 - p.2.1 ^ 2 + suppB K p.1 ^ 2 - p.2.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hI2 : IntervalIntegrable (fun t => Fn.crossX θ (suppA θ K t) (suppB K t)
      (deriv (suppA θ K) t) (deriv (suppB K) t)) volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => Fn.crossX θ (suppA θ K p.1) (suppB K p.1) p.2.1 p.2.2.1)
      (by unfold Fn.crossX Fn.kapA; fun_prop) (measurable_deriv _) (measurable_deriv _)
      measurable_const _ hda hdb hz
  rw [Qone, lemma832_partial hω0 hωθ hθ1 hK, curveJ_innerC_eq_partial hs hc hKc hne, FnP.PhiP]
  have : ∫ t in (0 : ℝ)..ω, Fn.lagr θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t)
      (deriv (suppB K) t) = (∫ t in (0 : ℝ)..ω, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) - ∫ t in (0 : ℝ)..ω,
        Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
    rfl
  rw [this]
  ring

/-- **Theorem 8.1.2(a) / 8.4.5(a) for a partial turn**: every ω-cap, `0 < ω < θ < π/2`, has
`Q_ω(K) ≤ Q*_I(θ, ω)`. This is Theorem 11.4.1(a). -/
theorem qone_le_QstarI (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K) :
    Qone θ ω K ≤ FnP.QstarI θ ω := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have ha1 : suppA θ K ω = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by
    simp only [suppB, be_zero]; exact hK.supp_top
  rw [Qone_eq_PhiP hω0 hωθ hθ1 hK]
  exact FnP.PhiP_le hω0 hωθ hθ1 hLa hLb ha1 hb1

end AngledSofa.Acute
