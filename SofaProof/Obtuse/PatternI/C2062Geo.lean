import SofaProof.Obtuse.PatternI.C2062Side
import SofaProof.Obtuse.PatternI.C2063Side
import SofaProof.Obtuse.PatternI.C2076Lem2061
import SofaProof.Obtuse.PatternI.S1911Lem1911

/-!
# Local geometry for Lemma 20.6.2

The pointwise steps of the proof of Lemma 20.6.2 (Section 20.6).

* `C2062.lipschitz_innerC`: the corner path `q` is Lipschitz.
* `C2062.interior_nonempty_cap`: a grounded cap with `ℓ_bot > 0` has interior points.
* `C2062.caseAl`, `C2062.caseBe`: the uses of Lemma 20.6.1(b). For `p ∈ e_K(ν)`,
  `d = ν − α(w)`: if `d ≤ θ − π` then `B_p(w) < 0`, and if `d ≥ π` then `A_p(w) < 0`.
* `C2062.transversal_al`, `C2062.transversal_be`: "Its normal cannot be `n` [...] Nor can it be
  `−n`": an active wall at which only one of `A_p`, `B_p` vanishes is not parallel to the
  tangent of `∂K` at `p`.
* `C2062.cone_facts`: "The negative cone is impossible [...] Neither generating normal can
  equal `n`."
* `C2062.signs`: the final sign argument. Our version adds the two outer-contact inequalities
  instead of using "at least one angle is acute".
* `C2062.hasDerivAt_aval`, `C2062.hasDerivAt_bval`, `C2062.contact_al`, `C2062.contact_be`: the
  derivatives `sF`, `−sG` of `A_p`, `B_p` at `p = q(u)`, and the outer contacts
  `r_α = p + u_α − sF v_α`, `r_β = p + u_β + sG v_β`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2062

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
  AngledSofa.Obtuse.PatternI.C2076
open scoped RealInnerProductSpace NNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The corner path is Lipschitz -/

theorem norm_v_sub_v_le (t s : ℝ) : ‖v t - v s‖ ≤ |t - s| := by
  rw [← u_add_pi_div_two, ← u_add_pi_div_two]
  have := norm_u_sub_u_le (t + π / 2) (s + π / 2)
  rwa [show t + π / 2 - (s + π / 2) = t - s by ring] at this

theorem norm_smul_sub_le (f g : ℝ) (x y : ℝ²) {R : ℝ} (hg : |g| ≤ R) (hx : ‖x‖ = 1) :
    ‖f • x - g • y‖ ≤ |f - g| + R * ‖x - y‖ := by
  have e : f • x - g • y = (f - g) • x + g • (x - y) := by module
  rw [e]
  calc ‖(f - g) • x + g • (x - y)‖ ≤ ‖(f - g) • x‖ + ‖g • (x - y)‖ := norm_add_le _ _
    _ = |f - g| + |g| * ‖x - y‖ := by
        rw [norm_smul, norm_smul, hx, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    _ ≤ |f - g| + R * ‖x - y‖ := by gcongr

/-- **The corner path `q` is Lipschitz.** -/
theorem lipschitz_innerC (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (hK : IsCompact K)
    (hne : K.Nonempty) : ∃ C : ℝ≥0, LipschitzWith C (innerC θ K) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK hne
  have hb : ∀ t, |supportFn K t| ≤ R := fun t => abs_supportFn_le hK hne hR t
  have hl : ∀ t s, |supportFn K t - supportFn K s| ≤ R * |t - s| :=
    fun t s => abs_supportFn_sub_le hK hne hR t s
  refine ⟨Real.toNNReal ((sin θ)⁻¹ * (4 * R) + (1 + cos θ)⁻¹ * 2),
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  have e : innerC θ K x - innerC θ K y =
      (sin θ)⁻¹ • ((supportFn K (be x) • v (al θ x) - supportFn K (be y) • v (al θ y)) -
        (supportFn K (al θ x) • v (be x) - supportFn K (al θ y) • v (be y))) -
      (1 + cos θ)⁻¹ • ((u (al θ x) - u (al θ y)) + (u (be x) - u (be y))) := by
    simp only [innerC, outerC, wθ]; module
  have hal : |al θ x - al θ y| = |x - y| := by simp only [al]; ring_nf
  have hbe : |be x - be y| = |x - y| := by simp only [be]; ring_nf
  have h1 := norm_smul_sub_le (supportFn K (be x)) (supportFn K (be y)) (v (al θ x))
    (v (al θ y)) (hb _) (norm_v _)
  have h2 := norm_smul_sub_le (supportFn K (al θ x)) (supportFn K (al θ y)) (v (be x))
    (v (be y)) (hb _) (norm_v _)
  have h3 := norm_v_sub_v_le (al θ x) (al θ y)
  have h4 := norm_v_sub_v_le (be x) (be y)
  have h5 := norm_u_sub_u_le (al θ x) (al θ y)
  have h6 := norm_u_sub_u_le (be x) (be y)
  have h7 := hl (be x) (be y)
  have h8 := hl (al θ x) (al θ y)
  rw [hal] at h3 h5 h8
  rw [hbe] at h4 h6 h7
  have hsi : 0 < (sin θ)⁻¹ := inv_pos.2 hs
  have hci : 0 < (1 + cos θ)⁻¹ := inv_pos.2 hc
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsi, abs_of_pos hci]
  have hA : ‖(supportFn K (be x) • v (al θ x) - supportFn K (be y) • v (al θ y)) -
      (supportFn K (al θ x) • v (be x) - supportFn K (al θ y) • v (be y))‖ ≤ 4 * R * |x - y| := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hB : ‖(u (al θ x) - u (al θ y)) + (u (be x) - u (be y))‖ ≤ 2 * |x - y| :=
    (norm_add_le _ _).trans (by linarith)
  have := mul_le_mul_of_nonneg_left hA hsi.le
  have := mul_le_mul_of_nonneg_left hB hci.le
  nlinarith

/-! ## Interior points -/

theorem inner_u_coords (z : ℝ²) (ψ : ℝ) : ⟪z, u ψ⟫ = z 0 * cos ψ + z 1 * sin ψ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, u_coord_zero, u_coord_one]
  ring

/-- **A grounded cap with a floor of positive length has interior points**: it contains the
two floor vertices and a point at height `1`. -/
theorem interior_nonempty_cap (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsCapI θ K)
    (hg : IsGrounded K) (hlen : 0 < floorLen K) : (interior K).Nonempty := by
  obtain ⟨-, hVR, hVL, -, -⟩ := lem2051 θ h0 hπ K hK hg
  have hKc := hK.isCompact
  have hne := hK.nonempty
  set T := vtxP K (π / 2)
  have hT : T ∈ edge K (π / 2) := vtxP_mem_edge hKc hne _
  have hT1 : T 1 = 1 := by
    have := hT.2
    change ⟪T, u (π / 2)⟫ = supportFn K (π / 2) at this
    rw [inner_u_pi_div_two, hK.supp_top] at this
    exact this
  set A := VL K
  set B := VR K
  have hA0 : A 0 = floorL K := rfl
  have hA1 : A 1 = 0 := rfl
  have hB0 : B 0 = floorR K := rfl
  have hB1 : B 1 = 0 := rfl
  set c : ℝ² := (1 / 3 : ℝ) • (A + B + T)
  have hc1 : c 1 = 1 / 3 := by
    simp only [c, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hA1, hB1, hT1]; norm_num
  have hpos : ∀ ψ, 0 < supportFn K ψ - ⟪c, u ψ⟫ := by
    intro ψ
    have h1 := le_supportFn hKc hVL.1 ψ
    have h2 := le_supportFn hKc hVR.1 ψ
    have h3 := le_supportFn hKc hT.1 ψ
    have hcu : ⟪c, u ψ⟫ = (⟪A, u ψ⟫ + ⟪B, u ψ⟫ + ⟪T, u ψ⟫) / 3 := by
      simp only [c, real_inner_smul_left, inner_add_left]; ring
    by_contra hn
    push Not at hn
    rw [hcu] at hn
    have eA : ⟪A, u ψ⟫ = supportFn K ψ := by linarith
    have eB : ⟪B, u ψ⟫ = supportFn K ψ := by linarith
    have eT : ⟪T, u ψ⟫ = supportFn K ψ := by linarith
    rw [inner_u_coords, hA0, hA1] at eA
    rw [inner_u_coords, hB0, hB1] at eB
    rw [inner_u_coords, hT1] at eT
    have hcos : cos ψ = 0 := by
      have : floorLen K * cos ψ = 0 := by unfold floorLen; linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hsin : sin ψ = 0 := by
      rw [hcos] at eA eT; linarith
    have := sin_sq_add_cos_sq ψ
    rw [hcos, hsin] at this; norm_num at this
  have hcont : ContinuousOn (fun ψ => supportFn K ψ - ⟪c, u ψ⟫) (Jθ θ) :=
    ((continuous_supportFn hKc hne).sub (continuous_const.inner continuous_u)).continuousOn
  obtain ⟨ψ₀, hψ₀, hmin⟩ := (isCompact_Icc : IsCompact (Jθ θ)).exists_isMinOn
    ⟨π / 2, pi_div_two_mem_Jθ (by linarith [pi_pos])⟩ hcont
  set ε := min (supportFn K ψ₀ - ⟪c, u ψ₀⟫) (1 / 3)
  have hε : 0 < ε := lt_min (hpos ψ₀) (by norm_num)
  refine ⟨c, mem_interior.2 ⟨Metric.ball c ε, fun z hz => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzu : ∀ ψ, |⟪z - c, u ψ⟫| ≤ ‖z - c‖ := fun ψ => by
    have := abs_real_inner_le_norm (z - c) (u ψ); rwa [norm_u, mul_one] at this
  have h2 : |z 1 - c 1| < 1 / 3 := by
    have := hzu (π / 2)
    rw [inner_u_pi_div_two, PiLp.sub_apply] at this
    exact this.trans_lt (hz.trans_le (min_le_right _ _))
  rw [hK.eq_iInter]
  refine ⟨?_, mem_iInter₂.2 fun ψ hψ => ?_⟩
  · rw [abs_lt, hc1] at h2
    constructor <;> linarith
  · show ⟪z, u ψ⟫ ≤ supportFn K ψ
    have h3 : ⟪z - c, u ψ⟫ < supportFn K ψ₀ - ⟪c, u ψ₀⟫ :=
      (le_abs_self _).trans_lt ((hzu ψ).trans_lt (hz.trans_le (min_le_left _ _)))
    have h4 : supportFn K ψ₀ - ⟪c, u ψ₀⟫ ≤ supportFn K ψ - ⟪c, u ψ⟫ := hmin hψ
    rw [inner_sub_left] at h3
    linarith

/-! ## Trigonometric case analysis -/

theorem sin_zero_cases {z : ℝ} (h1 : -π < z) (h2 : z < 2 * π) (h : sin z = 0) :
    z = 0 ∨ z = π := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hp := pi_pos
  have hn1 : (-1 : ℝ) < n := by nlinarith
  have hn2 : (n : ℝ) < 2 := by nlinarith
  have hn1' : (-1 : ℤ) < n := by exact_mod_cast hn1
  have hn2' : n < (2 : ℤ) := by exact_mod_cast hn2
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · left; rw [← hn]; simp
  · right; rw [← hn]; simp

theorem le_or_ge_of_sin_nonpos {z : ℝ} (h : sin z ≤ 0) : z ≤ 0 ∨ π ≤ z := by
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (sin_pos_of_pos_of_lt_pi hc.1 hc.2))

section cases

variable (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hK : IsCapI θ K) (hg : IsGrounded K)
  (hlen : 1 / sin θ < floorLen K) {p : ℝ²} {ν w : ℝ} (hp : p ∈ edge K ν) (hν : ν ∈ Jθ θ)
  (hw : w ∈ Icc 0 θ)
include h0 h1 hK hg hlen hp hν hw

theorem one_sub_neg : 1 - floorLen K * sin θ < 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  rw [div_lt_iff₀ hs] at hlen
  linarith

/-- If `ν − α(w) ≤ θ − π`, then `ν = α(t)` with `w − t ≥ π − θ`, so `B_p(w) < 0` by
Lemma 20.6.1(b). -/
theorem caseAl (hd : ν - al θ w ≤ θ - π) : Bval K p w < 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  obtain ⟨-, -, h3, -⟩ := lem2061 θ h0 h1 K hK hg
  set t := ν - π / 2 + θ
  have ht : ν = al θ t := by simp only [al, t]; ring
  have hν' := hν
  simp only [Jθ, mem_Icc] at hν'
  have htI : t ∈ Icc 0 θ := by
    simp only [al] at hd
    constructor <;> simp only [t] <;> linarith [hw.1, hw.2]
  have := h3 t htI p (ht ▸ hp) w hw (by simp only [al, t] at hd ⊢; linarith)
  linarith [one_sub_neg h0 h1 hK hg hlen hp hν hw]

/-- If `ν − α(w) ≥ π`, then `ν = β(t)` with `t − w ≥ π − θ`, so `A_p(w) < 0` by
Lemma 20.6.1(b). -/
theorem caseBe (hd : π ≤ ν - al θ w) : Aval θ K p w < 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  obtain ⟨-, -, -, h4⟩ := lem2061 θ h0 h1 K hK hg
  set t := ν - π / 2
  have ht : ν = be t := by simp only [be, t]; ring
  have hν' := hν
  simp only [Jθ, mem_Icc] at hν'
  have htI : t ∈ Icc 0 θ := by
    simp only [al] at hd
    constructor <;> simp only [t] <;> linarith [hw.1, hw.2]
  have := h4 t htI p (ht ▸ hp) w hw (by simp only [al, t] at hd ⊢; linarith)
  linarith [one_sub_neg h0 h1 hK hg hlen hp hν hw]

theorem aval_eq_one (he : ν = al θ w) : Aval θ K p w = 1 := by
  have := hp.2
  change ⟪p, u ν⟫ = supportFn K ν at this
  rw [Aval, ← he, this]; ring

theorem bval_eq_one (he : ν = be w) : Bval K p w = 1 := by
  have := hp.2
  change ⟪p, u ν⟫ = supportFn K ν at this
  rw [Bval, ← he, this]; ring

theorem d_range : -θ ≤ ν - al θ w ∧ ν - al θ w ≤ 2 * θ := by
  have hν' := hν
  simp only [Jθ, mem_Icc] at hν'
  simp only [al]
  constructor <;> linarith [hw.1, hw.2]

/-- **The active `α`-wall is transversal**: if `A_p(w) = 0`, then `⟪v_ν, u_α(w)⟫ ≠ 0`. -/
theorem transversal_al (hA : Aval θ K p w = 0) : ⟪v ν, u (al θ w)⟫ ≠ 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  intro h
  rw [inner_v_u_sin] at h
  obtain ⟨r1, r2⟩ := d_range h0 h1 hK hg hlen hp hν hw
  have hs : sin (ν - al θ w) = 0 := by
    rw [show ν - al θ w = -(al θ w - ν) by ring, sin_neg, h, neg_zero]
  rcases sin_zero_cases (by linarith) (by linarith) hs with hd | hd
  · rw [aval_eq_one h0 h1 hK hg hlen hp hν hw (by linarith)] at hA; norm_num at hA
  · linarith [caseBe h0 h1 hK hg hlen hp hν hw hd.ge]

/-- **The active `β`-wall is transversal**: if `B_p(w) = 0`, then `⟪v_ν, u_β(w)⟫ ≠ 0`. -/
theorem transversal_be (hB : Bval K p w = 0) : ⟪v ν, u (be w)⟫ ≠ 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  intro h
  rw [inner_v_u_sin] at h
  obtain ⟨r1, r2⟩ := d_range h0 h1 hK hg hlen hp hν hw
  have e : be w - ν = θ - (ν - al θ w) := by simp only [al, be]; ring
  rw [e] at h
  rcases sin_zero_cases (by linarith) (by linarith) h with hd | hd
  · rw [bval_eq_one h0 h1 hK hg hlen hp hν hw (by simp only [al, be] at hd ⊢; linarith)] at hB
    norm_num at hB
  · linarith [caseAl h0 h1 hK hg hlen hp hν hw (by linarith)]

/-- **The cone facts**: if `A_p(w) = B_p(w) = 0`, then with `d = ν − α(w)` neither `sin d` nor
`sin(θ − d)` vanishes, and they are not both negative. -/
theorem cone_facts (hA : Aval θ K p w = 0) (hB : Bval K p w = 0) :
    sin (ν - al θ w) ≠ 0 ∧ sin (θ - (ν - al θ w)) ≠ 0 ∧
      ¬ (sin (θ - (ν - al θ w)) ≤ 0 ∧ sin (ν - al θ w) ≤ 0) := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  obtain ⟨r1, r2⟩ := d_range h0 h1 hK hg hlen hp hν hw
  set d := ν - al θ w with hd_def
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · rcases sin_zero_cases (by linarith) (by linarith) h with hd | hd
    · rw [aval_eq_one h0 h1 hK hg hlen hp hν hw (by linarith)] at hA; norm_num at hA
    · linarith [caseBe h0 h1 hK hg hlen hp hν hw hd.ge]
  · rcases sin_zero_cases (by linarith) (by linarith) h with hd | hd
    · rw [bval_eq_one h0 h1 hK hg hlen hp hν hw (by simp only [al, be] at hd hd_def ⊢; linarith)]
        at hB
      norm_num at hB
    · linarith [caseAl h0 h1 hK hg hlen hp hν hw (by linarith)]
  · have hθ : 0 < θ := by linarith [pi_pos]
    rcases le_or_ge_of_sin_nonpos hy with hy' | hy'
    · rcases le_or_ge_of_sin_nonpos hx with hx' | hx'
      · linarith
      · linarith [caseAl h0 h1 hK hg hlen hp hν hw (by linarith)]
    · linarith [caseBe h0 h1 hK hg hlen hp hν hw hy']

end cases

/-- **The sign argument** (pure algebra). With `G y = F x` (tangency), `x, y ≠ 0`, `(x, y)` not
in the closed negative quadrant, `F, G` not of opposite strict signs (`p ∉ N`), `(F, G) ≠ 0`
(`q' ≠ 0`), and the two outer-contact inequalities, all four numbers are positive. -/
theorem signs {s c F G x y : ℝ} (hs : 0 < s) (hc : 0 < 1 + c) (hxy : G * y = F * x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hneg : ¬ (x ≤ 0 ∧ y ≤ 0)) (hFG1 : ¬ (F < 0 ∧ 0 < G))
    (hFG2 : ¬ (0 < F ∧ G < 0)) (hne : ¬ (F = 0 ∧ G = 0))
    (hα : x + y * (c - s * s * F) ≤ 0) (hβ : x * (c - s * s * G) + y ≤ 0) :
    0 < F ∧ 0 < G ∧ 0 < x ∧ 0 < y := by
  have hxy0 : 0 < x ∧ 0 < y := by
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · exact absurd ⟨hx'.le, hy'.le⟩ hneg
    · exfalso
      rcases lt_trichotomy F 0 with hF | hF | hF
      · have : 0 < F * x := mul_pos_of_neg_of_neg hF hx'
        have : 0 < G := by by_contra h; push Not at h; nlinarith
        exact hFG1 ⟨hF, this⟩
      · subst hF
        have : G = 0 := by
          rcases mul_eq_zero.1 (by linarith : G * y = 0) with h | h
          · exact h
          · exact absurd h hy
        exact hne ⟨rfl, this⟩
      · have : F * x < 0 := mul_neg_of_pos_of_neg hF hx'
        have : G < 0 := by by_contra h; push Not at h; nlinarith
        exact hFG2 ⟨hF, this⟩
    · exfalso
      rcases lt_trichotomy F 0 with hF | hF | hF
      · have : F * x < 0 := mul_neg_of_neg_of_pos hF hx'
        have : 0 < G := by by_contra h; push Not at h; nlinarith
        exact hFG1 ⟨hF, this⟩
      · subst hF
        have : G = 0 := by
          rcases mul_eq_zero.1 (by linarith : G * y = 0) with h | h
          · exact h
          · exact absurd h hy
        exact hne ⟨rfl, this⟩
      · have : 0 < F * x := mul_pos hF hx'
        have : G < 0 := by by_contra h; push Not at h; nlinarith
        exact hFG2 ⟨hF, this⟩
    · exact ⟨hx', hy'⟩
  obtain ⟨hx', hy'⟩ := hxy0
  rcases lt_trichotomy F 0 with hF | hF | hF
  · exfalso
    have hG : G < 0 := by
      have : F * x < 0 := mul_neg_of_neg_of_pos hF hx'
      by_contra h; push Not at h; nlinarith
    have e1 : 0 < y * (s * s * (-F)) := by
      have := mul_pos hs hs; have := mul_pos this (neg_pos.2 hF); positivity
    have e2 : 0 < x * (s * s * (-G)) := by
      have := mul_pos hs hs; have := mul_pos this (neg_pos.2 hG); positivity
    nlinarith
  · subst hF
    have : G = 0 := by
      rcases mul_eq_zero.1 (by linarith : G * y = 0) with h | h
      · exact h
      · exact absurd h hy
    exact absurd ⟨rfl, this⟩ hne
  · have hG : 0 < G := by
      have : 0 < F * x := mul_pos hF hx'
      by_contra h; push Not at h; nlinarith
    exact ⟨hF, hG, hx', hy'⟩

/-! ## Derivatives at a point of the corner path -/

theorem hasDerivAt_u_al (θ w : ℝ) : HasDerivAt (fun t => u (al θ t)) (v (al θ w)) w := by
  have h : HasDerivAt (fun t => al θ t) 1 w := by
    simpa [al] using (hasDerivAt_id w).add_const (π / 2 - θ)
  have := (hasDerivAt_u (al θ w)).scomp w h
  rw [one_smul] at this
  exact this

theorem hasDerivAt_u_be (w : ℝ) : HasDerivAt (fun t => u (be t)) (v (be w)) w := by
  have h : HasDerivAt (fun t => be t) 1 w := by
    simpa [be] using (hasDerivAt_id w).add_const (π / 2)
  have := (hasDerivAt_u (be w)).scomp w h
  rw [one_smul] at this
  exact this

section deriv

variable (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {q' : ℝ²} {w : ℝ}
  (hd : HasDerivAt (innerC θ K) q' w)
include hs hc hd

/-- `t ↦ A_p(t) = ⟪p − q(t), u_α(t)⟫` has derivative `⟪p − q(w), v_α⟫ − ⟪q', u_α⟫` at `w`. -/
theorem hasDerivAt_aval (p : ℝ²) :
    HasDerivAt (fun t => Aval θ K p t)
      (⟪p - innerC θ K w, v (al θ w)⟫ - ⟪q', u (al θ w)⟫) w := by
  have e : (fun t => Aval θ K p t) = fun t => ⟪p - innerC θ K t, u (al θ t)⟫ := by
    funext t; exact S2063.aval_eq hs hc p t
  rw [e]
  have := (hd.const_sub p).inner ℝ (hasDerivAt_u_al θ w)
  refine this.congr_deriv ?_
  rw [inner_neg_left]; ring

/-- `t ↦ B_p(t) = ⟪p − q(t), u_β(t)⟫` has derivative `⟪p − q(w), v_β⟫ − ⟪q', u_β⟫` at `w`. -/
theorem hasDerivAt_bval (p : ℝ²) :
    HasDerivAt (fun t => Bval K p t) (⟪p - innerC θ K w, v (be w)⟫ - ⟪q', u (be w)⟫) w := by
  have e : (fun t => Bval K p t) = fun t => ⟪p - innerC θ K t, u (be t)⟫ := by
    funext t; exact S2063.bval_eq hs hc p t
  rw [e]
  have := (hd.const_sub p).inner ℝ (hasDerivAt_u_be w)
  refine this.congr_deriv ?_
  rw [inner_neg_left]; ring

/-- **The outer `α`-contact**: for `r ∈ e_K(α(w))`, `⟪r, v_α(w)⟫ = ⟪q(w), v_α⟫ + ⟪q', u_α⟫`
(the derivative of `a = h_K ∘ α`, which is differentiable since `a = q · u_α + 1`). -/
theorem contact_al (hK : IsCompact K) {r : ℝ²} (hr : r ∈ edge K (al θ w)) :
    ⟪r, v (al θ w)⟫ = ⟪innerC θ K w, v (al θ w)⟫ + ⟪q', u (al θ w)⟫ := by
  have ha : HasDerivAt (fun t => supportFn K (al θ t) - ⟪r, u (al θ t)⟫)
      ((⟪innerC θ K w, v (al θ w)⟫ + ⟪q', u (al θ w)⟫) - ⟪r, v (al θ w)⟫) w := by
    have e : (fun t => supportFn K (al θ t) - ⟪r, u (al θ t)⟫) =
        fun t => (⟪innerC θ K t, u (al θ t)⟫ + 1) - ⟪r, u (al θ t)⟫ := by
      funext t; rw [inner_innerC_u_al hs hc]; ring
    rw [e]
    exact ((hd.inner ℝ (hasDerivAt_u_al θ w)).add_const 1).sub
      ((hasDerivAt_const w r).inner ℝ (hasDerivAt_u_al θ w)) |>.congr_deriv (by
        rw [inner_zero_left, add_zero])
  have hmin : IsLocalMin (fun t => supportFn K (al θ t) - ⟪r, u (al θ t)⟫) w := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := le_supportFn hK hr.1 (al θ t)
    have h2 : ⟪r, u (al θ w)⟫ = supportFn K (al θ w) := hr.2
    simp only [h2, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero ha
  linarith

/-- **The outer `β`-contact**: for `r ∈ e_K(β(w))`, `⟪r, v_β(w)⟫ = ⟪q(w), v_β⟫ + ⟪q', u_β⟫`. -/
theorem contact_be (hK : IsCompact K) {r : ℝ²} (hr : r ∈ edge K (be w)) :
    ⟪r, v (be w)⟫ = ⟪innerC θ K w, v (be w)⟫ + ⟪q', u (be w)⟫ := by
  have ha : HasDerivAt (fun t => supportFn K (be t) - ⟪r, u (be t)⟫)
      ((⟪innerC θ K w, v (be w)⟫ + ⟪q', u (be w)⟫) - ⟪r, v (be w)⟫) w := by
    have e : (fun t => supportFn K (be t) - ⟪r, u (be t)⟫) =
        fun t => (⟪innerC θ K t, u (be t)⟫ + 1) - ⟪r, u (be t)⟫ := by
      funext t; rw [inner_innerC_u_be hs hc]; ring
    rw [e]
    exact ((hd.inner ℝ (hasDerivAt_u_be w)).add_const 1).sub
      ((hasDerivAt_const w r).inner ℝ (hasDerivAt_u_be w)) |>.congr_deriv (by
        rw [inner_zero_left, add_zero])
  have hmin : IsLocalMin (fun t => supportFn K (be t) - ⟪r, u (be t)⟫) w := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := le_supportFn hK hr.1 (be t)
    have h2 : ⟪r, u (be w)⟫ = supportFn K (be w) := hr.2
    simp only [h2, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero ha
  linarith

end deriv

/-! ## One-sided signs from a derivative -/

theorem eventually_neg_right {f : ℝ → ℝ} {f' w : ℝ} (hf : HasDerivAt f f' w) (h0 : f w = 0)
    (h' : f' < 0) : ∀ᶠ t in 𝓝[>] w, f t < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE w)
  filter_upwards [hs.eventually (gt_mem_nhds h'), self_mem_nhdsWithin] with t ht (htw : w < t)
  rw [slope_def_field, h0, sub_zero] at ht
  have := sub_pos.2 htw
  rcases div_neg_iff.1 ht with h | h
  · linarith [h.2]
  · exact h.1

theorem eventually_neg_left {f : ℝ → ℝ} {f' w : ℝ} (hf : HasDerivAt f f' w) (h0 : f w = 0)
    (h' : 0 < f') : ∀ᶠ t in 𝓝[<] w, f t < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsLT_le_nhdsNE w)
  filter_upwards [hs.eventually (lt_mem_nhds h'), self_mem_nhdsWithin] with t ht (htw : t < w)
  rw [slope_def_field, h0, sub_zero] at ht
  have := sub_neg.2 htw
  rcases div_pos_iff.1 ht with h | h
  · linarith [h.2]
  · exact h.1

end AngledSofa.Obtuse.PatternI.C2062
