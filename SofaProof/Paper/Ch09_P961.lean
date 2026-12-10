import SofaProof.Paper.Ch09_T962
import SofaProof.Paper.Ch09_L932
import SofaProof.Obtuse.PatternI.S1961Quad

/-!
# Proposition 9.6.1 (`Q_θ` in support data)

**Proposition 9.6.1.** For every `(K, B, D) ∈ L_θ`, with `q = q_K` and `κ_α`, `κ_β` as in
(8.3),

  `Q_θ(K, B, D) = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²) − ½ ∫_φ^χ q × q'
      + ½ (1 − a(φ)) κ_α(φ) − ½ ∫_φ^θ (p'² − p²) − ½ (1 − b(χ)) κ_β(χ) − ½ ∫_0^χ (r'² − r²)`,

where `a = h_K ∘ α`, `b = h_K ∘ β`, `p(t) = h_B(α(t) + π)`, `r(t) = h_D(β(t) + π)`. The
right-hand side is `thm962Q θ φ χ a b p r` (`Ch09_T962.lean`), with `q × q'` written in support
data as `Acute.Fn.crossX` (`κ_α = Acute.Fn.kapA`, `κ_β = thm962kapB`).

The printed proof: the terms `|K|` and `−J(q_K|_I)` of Definition 9.5.1 give the first line
(Lemma 8.3.2); (9.1) of Lemma 9.3.2 applied to the two tails, joined to `q`, gives the rest.

* `prop961_area`: Lemma 8.3.2 for a convex body whose support function is `X cos` on the right
  side gap `[−π/2, α(0)]` and `Y cos` on the left side gap `[β(θ), 3π/2]`, any `0 < θ < π`;
* `prop961_gaps_capθ`: the two gaps of a θ-cap, `0 < θ ≤ π/2` (the right angle included);
* `prop961_core`: `J(q_K|_{[φ, χ]}) = ½ ∫_φ^χ q × q'` in support data;
* `prop961_of`: the identity for general `0 < φ < θ`, `0 < χ < θ < π`, from the side gaps, the
  top support and the four wall equalities of Definition 9.4.6;
* `prop961`: **Proposition 9.6.1** as printed, for `(K, B, D) ∈ L_θ` (Definition 9.4.6,
  `0 < θ ≤ π/2`, `0 < φ < θ/2`, `χ = θ − φ`);
* `prop961_triplesI`: the same identity on the obtuse triples `L_θ(φ, χ)` of Definition 19.2.1
  (`π/2 < θ < π`, general `0 < φ < χ < θ`), as the remark after Proposition 9.6.5 states.

The polarized form `Acute.Conc96.two_mul_Qmix_sub` (`Conc96Quad.lean`) is a consequence.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open AngledSofa.Acute
open scoped RealInnerProductSpace Interval

variable {θ φ χ : ℝ} {K B D : Set ℝ²}

/-! ## The cap term (Lemma 8.3.2 with the two side gaps) -/

/-- **Lemma 8.3.2** for any `0 < θ < π`: if `h_K = X cos` on `[−π/2, α(0)]` and `h_K = Y cos` on
`[β(θ), 3π/2]`, then `|K| = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²)`. -/
theorem prop961_area (hθ0 : 0 < θ) (hθπ : θ < π) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hne : K.Nonempty) {X Y : ℝ} (hX : ∀ ψ ∈ Icc (-(π / 2)) (al θ 0), supportFn K ψ = X * cos ψ)
    (hY : ∀ ψ ∈ Icc (be θ) (3 * π / 2), supportFn K ψ = Y * cos ψ) :
    (volume K).toReal =
      (1 / 2) * (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) +
      cos θ / sin θ / 2 * (suppA θ K 0 ^ 2 + suppB K θ ^ 2) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  obtain ⟨L, hL⟩ := lipschitzWith_supportFn_add hKc hne 0
  simp only [add_zero] at hL
  have iE := Conc96.Sq.intervalIntegrable_E hL
  have hV := volumeReal_eq_integral_sq_sub_sq_of_convex hKc hKv hne (-(π / 2))
  rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hV
  have hV' : (volume K).toReal = -(1 / 2) *
      ∫ ψ in (-(π / 2))..(3 * π / 2), (deriv (supportFn K) ψ ^ 2 - supportFn K ψ ^ 2) := by
    rw [← measureReal_def, hV]
    have : ∫ ψ in (-(π / 2))..(3 * π / 2), (supportFn K ψ ^ 2 - edgeMax K ψ ^ 2) =
        -∫ ψ in (-(π / 2))..(3 * π / 2), (deriv (supportFn K) ψ ^ 2 - supportFn K ψ ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_deriv_supportFn hKc hne] with t ht _
      rw [ht]; ring
    rw [this]; ring
  rw [hV', ← intervalIntegral.integral_add_adjacent_intervals (iE _ (al θ 0)) (iE (al θ 0) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (al θ 0) (π / 2)) (iE (π / 2) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (π / 2) (be θ)) (iE (be θ) _)]
  have hal : -(π / 2) ≤ al θ 0 := by simp only [al]; linarith
  have hbe : be θ ≤ 3 * π / 2 := by simp only [be]; linarith
  have g1 := Conc96.integral_E_cos (g := supportFn K) hal hX
  have g2 := Conc96.integral_E_cos (g := supportFn K) hbe hY
  have a1 := Conc96.integral_E_shift' (supportFn K) (suppA θ K) (al θ 0) (π / 2) (π / 2 - θ)
    fun t => by simp only [suppA, al]; try ring_nf
  have a2 := Conc96.integral_E_shift' (supportFn K) (suppB K) (π / 2) (be θ) (π / 2)
    fun t => by simp only [suppB, be]; try ring_nf
  rw [show al θ 0 - (π / 2 - θ) = 0 by simp only [al]; ring,
    show π / 2 - (π / 2 - θ) = θ by ring] at a1
  rw [show π / 2 - π / 2 = (0:ℝ) by ring, show be θ - π / 2 = θ by simp only [be]; ring] at a2
  have x0 : suppA θ K 0 = X * sin θ := by
    rw [suppA, hX _ ⟨hal, le_rfl⟩]
    simp only [al, zero_add, cos_pi_div_two_sub]
  have yθ : suppB K θ = -(Y * sin θ) := by
    rw [suppB, hY _ ⟨le_rfl, hbe⟩]
    simp only [be, cos_add_pi_div_two]; ring
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have iA := Conc96.Sq.intervalIntegrable_E hLa 0 θ
  have iB := Conc96.Sq.intervalIntegrable_E hLb 0 θ
  have hsum : ∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
      suppB K t ^ 2 - deriv (suppB K) t ^ 2) =
      -((∫ t in (0 : ℝ)..θ, (deriv (suppA θ K) t ^ 2 - suppA θ K t ^ 2)) +
        ∫ t in (0 : ℝ)..θ, (deriv (suppB K) t ^ 2 - suppB K t ^ 2)) := by
    rw [← intervalIntegral.integral_add iA iB, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [g1, g2, a1, a2, hsum, x0, yθ]
  have e1 : sin (al θ 0) = cos θ := by simp only [al, zero_add, sin_pi_div_two_sub]
  have e2 : cos (al θ 0) = sin θ := by simp only [al, zero_add, cos_pi_div_two_sub]
  have e3 : sin (be θ) = cos θ := by simp only [be, sin_add_pi_div_two]
  have e4 : cos (be θ) = -sin θ := by simp only [be, cos_add_pi_div_two]
  have e5 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  rw [e1, e2, e3, e4, e5, sin_neg, cos_neg, cos_pi_div_two]
  field_simp
  ring

/-- The two side gaps of a θ-cap, `0 < θ ≤ π/2`: `h_K = X cos` on `[−π/2, α(0)]` (spanned by
the corner `V_R`) and `h_K = Y cos` on `[β(θ), 3π/2]` (spanned by `V_L`), Lemma 5.3.2. -/
theorem prop961_gaps_capθ (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) :
    (∃ X : ℝ, ∀ ψ ∈ Icc (-(π / 2)) (al θ 0), supportFn K ψ = X * cos ψ) ∧
      ∃ Y : ℝ, ∀ ψ ∈ Icc (be θ) (3 * π / 2), supportFn K ψ = Y * cos ψ := by
  have hpi := pi_pos
  obtain ⟨pR, hpR, hpRa, hpR1⟩ := Conc96.capθ_exists_cornerR hθ0 hθ1 hK
  obtain ⟨pL, hpL, hpLb, hpL1⟩ := Conc96.capθ_exists_cornerL hθ0 hθ1 hK
  have hcoord : ∀ (p : ℝ²) (ψ : ℝ), ⟪p, u ψ⟫ = p 0 * cos ψ + p 1 * sin ψ := fun p ψ => by
    simp only [inner_eq, u_coord_zero, u_coord_one]
  refine ⟨⟨pR 0, fun ψ hψ => ?_⟩, ⟨pL 0, fun ψ hψ => ?_⟩⟩
  · have ha : ⟪pR, u (-(π / 2))⟫ = supportFn K (-(π / 2)) := by
      have h2 := supportFn_add_two_pi K (-(π / 2))
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, hK.supp_floor] at h2
      rw [← h2, hcoord, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, hpR1]
      ring
    rw [Conc96.supportFn_eq_of_wedge hK.isCompact hK.nonempty hpR (by simp only [al]; linarith)
      (by simp only [al]; linarith) ha hpRa hψ, hcoord, hpR1]
    ring
  · have hb : ⟪pL, u (3 * π / 2)⟫ = supportFn K (3 * π / 2) := by
      rw [hK.supp_floor, hcoord, hpL1,
        show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]
      ring
    rw [Conc96.supportFn_eq_of_wedge hK.isCompact hK.nonempty hpL (by simp only [be]; linarith)
      (by simp only [be]; linarith) hpLb hb hψ, hcoord, hpL1]
    ring

/-! ## The core term -/

/-- `J(q_K|_{[φ, χ]}) = ½ ∫_φ^χ q × q'`, with `q × q'` in support data (`Acute.Fn.crossX`). -/
theorem prop961_core (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hKc : IsCompact K)
    (hne : K.Nonempty) (φ χ : ℝ) :
    Acute.curveJ (innerC θ K) φ χ = (1 / 2) * ∫ t in φ..χ,
      Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  unfold Acute.curveJ
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hLa.ae_differentiableAt, hLb.ae_differentiableAt] with t hta htb _
  exact cross_innerC_deriv hs hc hta htb

/-- `q_K · v_{α(t)} = κ_α(t)`. -/
theorem prop961_kapA (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    ⟪innerC θ K t, v (al θ t)⟫ = Fn.kapA θ (suppA θ K t) (suppB K t) := by
  rw [innerC_eq_frame hs hc t, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_v_v]
  have h : ⟪u (al θ t), v (al θ t)⟫ = 0 := by rw [real_inner_comm]; exact inner_v_u _
  rw [h]; ring

/-- `q_K · v_{β(t)} = κ_β(t) = (c (b − 1) − (a − 1))/s`. -/
theorem prop961_kapB (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    ⟪innerC θ K t, v (be t)⟫ = thm962kapB θ (suppA θ K t) (suppB K t) := by
  rw [innerC_eq_frame hs hc t, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : ⟪u (al θ t), v (be t)⟫ = -sin θ := by
    simp only [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, al, be]
    rw [show t + (π / 2 - θ) = (t + π / 2) - θ by ring, cos_sub, sin_sub]
    linear_combination (-sin θ) * sin_sq_add_cos_sq (t + π / 2)
  have h2 : ⟪v (al θ t), v (be t)⟫ = cos θ := by
    simp only [inner_eq, v_coord_zero, v_coord_one, al, be]
    rw [show t + (π / 2 - θ) = (t + π / 2) - θ by ring, cos_sub, sin_sub]
    linear_combination (cos θ) * sin_sq_add_cos_sq (t + π / 2)
  rw [h1, h2, thm962kapB, Fn.kapA]
  field_simp
  linear_combination (-(suppA θ K t - 1)) * sin_sq_add_cos_sq θ

/-! ## The assembled identity -/

/-- **Proposition 9.6.1**, general form: for `0 < φ < θ`, `0 < χ < θ < π`, a compact convex `K`
with `h_K(π/2) = 1` whose support is `X cos`, `Y cos` on the two side gaps, and compact
nonempty `B`, `D` with the wall equalities `a + p = 1` at `t = φ, θ` and `b + r = 1` at
`t = 0, χ`, the functional `Q_θ` of Definition 9.5.1 (cuts `φ`, `χ`) is the expression of
Proposition 9.6.1 in the support data. -/
theorem prop961_of (hφ0 : 0 < φ) (hφθ : φ < θ) (hχ0 : 0 < χ) (hθπ : θ < π)
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hne : K.Nonempty) (htop : supportFn K (π / 2) = 1)
    {X Y : ℝ} (hX : ∀ ψ ∈ Icc (-(π / 2)) (al θ 0), supportFn K ψ = X * cos ψ)
    (hY : ∀ ψ ∈ Icc (be θ) (3 * π / 2), supportFn K ψ = Y * cos ψ)
    (hBc : IsCompact B) (hBne : B.Nonempty) (hDc : IsCompact D) (hDne : D.Nonempty)
    (wBl : supportFn K (al θ φ) + supportFn B (al θ φ + π) = 1)
    (wBr : supportFn K (al θ θ) + supportFn B (al θ θ + π) = 1)
    (wDl : supportFn K (be 0) + supportFn D (be 0 + π) = 1)
    (wDr : supportFn K (be χ) + supportFn D (be χ + π) = 1) :
    Obtuse.PatternI.QθI θ φ χ K B D =
      thm962Q θ φ χ (suppA θ K) (suppB K) (fun t => supportFn B (al θ t + π))
        (fun t => supportFn D (be t + π)) := by
  have hpi := pi_pos
  have hθ0 : 0 < θ := by linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rw [cos_pi] at this; linarith
  -- the floor supports of the tails
  have hB0 : supportFn B (3 * π / 2) = 0 := by
    rw [al_self, htop, show π / 2 + π = 3 * π / 2 by ring] at wBr
    linarith
  have hD0 : supportFn D (3 * π / 2) = 0 := by
    rw [be_zero, htop, show π / 2 + π = 3 * π / 2 by ring] at wDl
    linarith
  -- the cap
  have hA := prop961_area hθ0 hθπ hKc hKv hne hX hY
  -- the core
  have hcore := prop961_core hs.ne' hc hKc hne φ χ
  -- the tail `B`
  have habB : al θ φ + π < 3 * π / 2 := by simp only [al]; linarith
  have hPB : ⟪innerC θ K φ, u (al θ φ + π)⟫ = supportFn B (al θ φ + π) := by
    rw [u_add_pi, inner_neg_right, inner_innerC_u_al hs.ne' hc]
    linarith
  have tB := lemma932_body hBc hBne habB hPB (inner_vtxM_u B (3 * π / 2))
  rw [Conc96.segJ_self', add_zero] at tB
  -- the tail `D`
  have habD : 3 * π / 2 < be χ + π := by simp only [be]; linarith
  have hQD : ⟪innerC θ K χ, u (be χ + π)⟫ = supportFn D (be χ + π) := by
    rw [u_add_pi, inner_neg_right, inner_innerC_u_be hs.ne' hc]
    linarith
  have tD := lemma932_body hDc hDne habD (inner_vtxP_u D (3 * π / 2)) hQD
  rw [Conc96.segJ_self', zero_add] at tD
  -- the tail integrals in the time variable
  have iB := Conc96.integral_E_shift' (supportFn B) (fun t => supportFn B (al θ t + π))
    (al θ φ + π) (3 * π / 2) (π / 2 - θ + π) fun t => by simp only [al]; ring_nf
  rw [show al θ φ + π - (π / 2 - θ + π) = φ by simp only [al]; ring,
    show 3 * π / 2 - (π / 2 - θ + π) = θ by ring] at iB
  have iD := Conc96.integral_E_shift' (supportFn D) (fun t => supportFn D (be t + π))
    (3 * π / 2) (be χ + π) (π / 2 + π) fun t => by simp only [be]; ring_nf
  rw [show 3 * π / 2 - (π / 2 + π) = 0 by ring,
    show be χ + π - (π / 2 + π) = χ by simp only [be]; ring] at iD
  have nB : ∫ ψ in (al θ φ + π)..(3 * π / 2), (supportFn B ψ ^ 2 - deriv (supportFn B) ψ ^ 2) =
      -∫ ψ in (al θ φ + π)..(3 * π / 2), (deriv (supportFn B) ψ ^ 2 - supportFn B ψ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have nD : ∫ ψ in (3 * π / 2)..(be χ + π), (supportFn D ψ ^ 2 - deriv (supportFn D) ψ ^ 2) =
      -∫ ψ in (3 * π / 2)..(be χ + π), (deriv (supportFn D) ψ ^ 2 - supportFn D ψ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by ring
  -- the tangential coordinates at the cuts
  have kB : ⟪innerC θ K φ, v (al θ φ + π)⟫ = -Fn.kapA θ (suppA θ K φ) (suppB K φ) := by
    rw [Conc96.v_add_pi', inner_neg_right, prop961_kapA hs.ne' hc]
  have kD : ⟪innerC θ K χ, v (be χ + π)⟫ = -thm962kapB θ (suppA θ K χ) (suppB K χ) := by
    rw [Conc96.v_add_pi', inner_neg_right, prop961_kapB hs.ne' hc]
  have pφ : supportFn B (al θ φ + π) = 1 - suppA θ K φ := by rw [suppA]; linarith
  have rχ : supportFn D (be χ + π) = 1 - suppB K χ := by rw [suppB]; linarith
  rw [lemma932I, nB, iB, hB0, pφ, kB] at tB
  rw [lemma932I, nD, iD, hD0, rχ, kD] at tD
  unfold Obtuse.PatternI.QθI thm962Q
  rw [hA, hcore]
  linear_combination tB + tD

/-- **Proposition 9.6.1 (`Q_θ` in support data)**, as printed: for every `(K, B, D) ∈ L_θ`
(Definition 9.4.6; `0 < θ ≤ π/2`, `0 < φ < θ/2`, `χ = θ − φ`),
`Q_θ(K, B, D) = ½ ∫_0^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²) − ½ ∫_φ^χ q × q'
  + ½ (1 − a(φ)) κ_α(φ) − ½ ∫_φ^θ (p'² − p²) − ½ (1 − b(χ)) κ_β(χ) − ½ ∫_0^χ (r'² − r²)`. -/
theorem prop961 (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hT : InTriples θ φ K B D) :
    Qθ θ φ K B D =
      thm962Q θ φ (θ - φ) (suppA θ K) (suppB K) (fun t => supportFn B (al θ t + π))
        (fun t => supportFn D (be t + π)) := by
  have hpi := pi_pos
  have hK := hT.injCap.isCap
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := prop961_gaps_capθ hθ0 hθ1 hK
  exact prop961_of hφ0 (by linarith) (by linarith) (by linarith) hK.isCompact hK.convex
    hK.nonempty hK.supp_top hX hY hT.body_B.isCompact hT.body_B.nonempty hT.body_D.isCompact
    hT.body_D.nonempty hT.wallB_left hT.wallB_right hT.wallD_left hT.wallD_right

/-- **Proposition 9.6.1** on the obtuse triples `L_θ(φ, χ)` of Definition 19.2.1
(`π/2 < θ < π`, any cuts `0 < φ < χ < θ`). -/
theorem prop961_triplesI (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφχ : φ < χ)
    (hχθ : χ < θ) (hP : Obtuse.PatternI.InTriplesI θ φ χ K B D) :
    Obtuse.PatternI.QθI θ φ χ K B D =
      thm962Q θ φ χ (suppA θ K) (suppB K) (fun t => supportFn B (al θ t + π))
        (fun t => supportFn D (be t + π)) := by
  obtain ⟨X, hX⟩ := Obtuse.PatternI.capI_gapR hθ1 hθ2 hP.cap hP.grounded
  obtain ⟨Y, hY⟩ := Obtuse.PatternI.capI_gapL hθ1 hθ2 hP.cap hP.grounded
  exact prop961_of hφ0 (hφχ.trans hχθ) (hφ0.trans hφχ) hθ2 hP.cap.isCompact hP.cap.convex
    hP.cap.nonempty hP.cap.supp_top hX hY hP.body_B.isCompact hP.body_B.nonempty
    hP.body_D.isCompact hP.body_D.nonempty hP.wallB_left hP.wallB_right hP.wallD_left
    hP.wallD_right

end AngledSofa.Paper
