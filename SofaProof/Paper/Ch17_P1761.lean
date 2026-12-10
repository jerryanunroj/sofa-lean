import SofaProof.Obtuse.PatternII.TearCap
import SofaProof.Obtuse.PatternII.FullHeight
import SofaProof.Paper.Ch17Lem1751

/-!
# Proposition 17.6.1(a), (b): the teardrop data

**Proposition 17.6.1** (The teardrop cap). Let `d_T = (a_T, b_T)` with `a_T = e₁ · A`,
`b_T = e₂ · C`.
(a) `d_T` is a smooth cap, with `ρ₁ = ϱ_A`, `ρ₂ = ϱ_C` and `V = A(0) = C(γ)`. Its cap
`K_T = K_{d_T}` is `T_θ` extended to the left, `K_T = {z − (r, 0) : z ∈ T_θ, r ≥ 0}`, and
`q_{K_T} = q`.
(b) Its arm lengths are `f_T = τ − s ϱ_C` and `g_T = τ − s ϱ_A`. So `f_T, g_T ≤ τ − ℓ`, and `q₂`
decreases strictly and `K_T` satisfies (C).

Already in the repository: `q_{K_T} = q` (`Obtuse.qII_capT`), the data of `T_θ` on `[0, γ]`
(`dataA_teardrop`, `dataB_teardrop`) and part (d) (`prop1761d`). This file proves the rest of
(a) and all of (b).

* `aT`, `bT`: the teardrop data `a_T(t) = e₁(t) · A(t)`, `b_T(t) = e₂(t) · C(t)`, for all real
  `t` (the arcs `A`, `C` of Definition 14.1.2 are defined for all `t`).
* `prop1761a`: (a). `d_T` is a smooth cap (`Lem1751.IsSmoothCap`, which contains `d_T ∈ H₁`),
  `a_T + a_T'' = ϱ_A` and `b_T + b_T'' = ϱ_C` everywhere, the tip is `V = A(0) = C(γ) = 0`, the
  contacts built from the data are the arcs (`Tip.AH θ a_T = A`, `Tip.CH b_T = C`),
  `K_{d_T} = K_T`, `K_T = {z − (r, 0) : z ∈ T_θ, r ≥ 0}`, and `q_{K_T} = q`.
* `prop1761b`: (b). The arm lengths of the data, `f = e₁ · y′`, `g = −e₂ · y′` (`Tip.fH`,
  `Tip.gH`, (17.2)), are `τ − s ϱ_C` and `τ − s ϱ_A` at every time, with `τ = s/(1 + c)`; they
  coincide with the arm lengths computed from the data of the cap `K_T` at interior times; on
  `[0, γ]` they are at most `τ − ℓ` with `ℓ = s ϱ_A(0)` (`Teardrop.edgeLength`, the edge length
  of Lemma 14.2.3); `q₂` decreases strictly on `[0, γ]`; and `K_T` satisfies (C).

Part (c) (`DQ(d_T)[L] = 0` for `L ∈ H₀`) is not formalized here. Throughout `π/2 < θ < π`,
the range of Chapter 17 and of Lemma 17.5.1.
-/

noncomputable section

namespace AngledSofa.Obtuse.P1761

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.Lem1751
open scoped RealInnerProductSpace

/-- The teardrop datum `a_T(t) = e₁(t) · A(t)`. -/
def aT (θ t : ℝ) : ℝ := ⟪Teardrop.A θ t, e1 θ t⟫

/-- The teardrop datum `b_T(t) = e₂(t) · C(t)`. -/
def bT (θ t : ℝ) : ℝ := ⟪Teardrop.C θ t, e2 t⟫

/-- `a_T′ = v₁ · A`. -/
def aT1 (θ t : ℝ) : ℝ := Teardrop.Ax θ t * cos (θ + t) + Teardrop.Ay θ t * sin (θ + t)

/-- `b_T′ = v₂ · C`. -/
def bT1 (θ t : ℝ) : ℝ := Teardrop.Cx θ t * cos t + Teardrop.Cy θ t * sin t

variable {θ : ℝ}

theorem v1_zero' (θ t : ℝ) : v1 θ t 0 = cos (θ + t) := by simp [v1, u]
theorem v1_one' (θ t : ℝ) : v1 θ t 1 = sin (θ + t) := by simp [v1, u]
theorem v2_zero' (t : ℝ) : v2 t 0 = cos t := by simp [v2, u]
theorem v2_one' (t : ℝ) : v2 t 1 = sin t := by simp [v2, u]

theorem aT_eq (θ t : ℝ) :
    aT θ t = Teardrop.Ax θ t * sin (θ + t) - Teardrop.Ay θ t * cos (θ + t) := by
  rw [aT, inner_eq, Teardrop.A_eq, e1_zero, e1_one]; simp; ring

theorem bT_eq (θ t : ℝ) : bT θ t = Teardrop.Cx θ t * sin t - Teardrop.Cy θ t * cos t := by
  rw [bT, inner_eq, Teardrop.C_eq, e2_zero, e2_one]; simp; ring

theorem hasDerivAt_sin_add' (θ t : ℝ) :
    HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := by
  exact (((hasDerivAt_id' t).const_add θ).sin).congr_deriv (by ring)

theorem hasDerivAt_cos_add' (θ t : ℝ) :
    HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := by
  exact (((hasDerivAt_id' t).const_add θ).cos).congr_deriv (by ring)

theorem hasDerivAt_aT (θ t : ℝ) : HasDerivAt (aT θ) (aT1 θ t) t := by
  have e : aT θ = fun t => Teardrop.Ax θ t * sin (θ + t) - Teardrop.Ay θ t * cos (θ + t) :=
    funext (aT_eq θ)
  rw [e]
  exact (((Teardrop.hasDerivAt_Ax θ t).mul (hasDerivAt_sin_add' θ t)).sub
    ((Teardrop.hasDerivAt_Ay θ t).mul (hasDerivAt_cos_add' θ t))).congr_deriv (by rw [aT1]; ring)

theorem hasDerivAt_aT1 (θ t : ℝ) : HasDerivAt (aT1 θ) (Teardrop.ρA θ t - aT θ t) t := by
  exact (((Teardrop.hasDerivAt_Ax θ t).mul (hasDerivAt_cos_add' θ t)).add
    ((Teardrop.hasDerivAt_Ay θ t).mul (hasDerivAt_sin_add' θ t))).congr_deriv (by
      rw [aT_eq]; linear_combination Teardrop.ρA θ t * sin_sq_add_cos_sq (θ + t))

theorem hasDerivAt_bT (θ t : ℝ) : HasDerivAt (bT θ) (bT1 θ t) t := by
  have e : bT θ = fun t => Teardrop.Cx θ t * sin t - Teardrop.Cy θ t * cos t := funext (bT_eq θ)
  rw [e]
  exact (((Teardrop.hasDerivAt_Cx θ t).mul (hasDerivAt_sin t)).sub
    ((Teardrop.hasDerivAt_Cy θ t).mul (hasDerivAt_cos t))).congr_deriv (by rw [bT1]; ring)

theorem hasDerivAt_bT1 (θ t : ℝ) : HasDerivAt (bT1 θ) (Teardrop.ρC θ t - bT θ t) t := by
  exact (((Teardrop.hasDerivAt_Cx θ t).mul (hasDerivAt_cos t)).add
    ((Teardrop.hasDerivAt_Cy θ t).mul (hasDerivAt_sin t))).congr_deriv (by
      rw [bT_eq]; linear_combination Teardrop.ρC θ t * sin_sq_add_cos_sq t)

theorem deriv_aT (θ : ℝ) : deriv (aT θ) = aT1 θ := funext fun t => (hasDerivAt_aT θ t).deriv

theorem deriv_bT (θ : ℝ) : deriv (bT θ) = bT1 θ := funext fun t => (hasDerivAt_bT θ t).deriv

theorem deriv_deriv_aT (θ : ℝ) : deriv (deriv (aT θ)) = fun t => Teardrop.ρA θ t - aT θ t := by
  rw [deriv_aT]; exact funext fun t => (hasDerivAt_aT1 θ t).deriv

theorem deriv_deriv_bT (θ : ℝ) : deriv (deriv (bT θ)) = fun t => Teardrop.ρC θ t - bT θ t := by
  rw [deriv_bT]; exact funext fun t => (hasDerivAt_bT1 θ t).deriv

theorem contDiff_aT (θ : ℝ) : ContDiff ℝ 2 (aT θ) := by
  have hc : Continuous (aT θ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_aT θ t).continuousAt
  have h1 : ContDiff ℝ 1 (aT1 θ) := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_aT1 θ t).differentiableAt, by
      rw [show deriv (aT1 θ) = fun t => Teardrop.ρA θ t - aT θ t from
        funext fun t => (hasDerivAt_aT1 θ t).deriv]
      exact (Teardrop.continuous_ρA θ).sub hc⟩
  have : ContDiff ℝ (1 + 1) (aT θ) := contDiff_succ_iff_deriv.2
    ⟨fun t => (hasDerivAt_aT θ t).differentiableAt, by simp, by rwa [deriv_aT]⟩
  rwa [one_add_one_eq_two] at this

theorem contDiff_bT (θ : ℝ) : ContDiff ℝ 2 (bT θ) := by
  have hc : Continuous (bT θ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_bT θ t).continuousAt
  have h1 : ContDiff ℝ 1 (bT1 θ) := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_bT1 θ t).differentiableAt, by
      rw [show deriv (bT1 θ) = fun t => Teardrop.ρC θ t - bT θ t from
        funext fun t => (hasDerivAt_bT1 θ t).deriv]
      exact (Teardrop.continuous_ρC θ).sub hc⟩
  have : ContDiff ℝ (1 + 1) (bT θ) := contDiff_succ_iff_deriv.2
    ⟨fun t => (hasDerivAt_bT θ t).differentiableAt, by simp, by rwa [deriv_bT]⟩
  rwa [one_add_one_eq_two] at this

/-- The contact built from the data is the arc: `a_T e₁ + a_T′ v₁ = A`. -/
theorem AH_aT (θ : ℝ) : Tip.AH θ (aT θ) = Teardrop.A θ := by
  funext t
  rw [Tip.AH, Tip.Av, deriv_aT]
  ext i; fin_cases i
  · simp [e1_zero, v1_zero', aT_eq, aT1, Teardrop.A_eq]
    linear_combination Teardrop.Ax θ t * sin_sq_add_cos_sq (θ + t)
  · simp [e1_one, v1_one', aT_eq, aT1, Teardrop.A_eq]
    linear_combination Teardrop.Ay θ t * sin_sq_add_cos_sq (θ + t)

/-- The contact built from the data is the arc: `b_T e₂ + b_T′ v₂ = C`. -/
theorem CH_bT (θ : ℝ) : Tip.CH (bT θ) = Teardrop.C θ := by
  funext t
  rw [Tip.CH, Tip.Cv, deriv_bT]
  ext i; fin_cases i
  · simp [e2_zero, v2_zero', bT_eq, bT1, Teardrop.C_eq]
    linear_combination Teardrop.Cx θ t * sin_sq_add_cos_sq t
  · simp [e2_one, v2_one', bT_eq, bT1, Teardrop.C_eq]
    linear_combination Teardrop.Cy θ t * sin_sq_add_cos_sq t

theorem A_zero (θ : ℝ) : Teardrop.A θ 0 = 0 := by
  ext i; fin_cases i <;> simp [Teardrop.A_eq, Teardrop.Ax_zero, Teardrop.Ay_zero]

theorem C_gamma (θ : ℝ) : Teardrop.C θ (π - θ) = 0 := by
  ext i; fin_cases i <;> simp [Teardrop.C_eq, Teardrop.Cx_end, Teardrop.Cy_end]

theorem aT_zero (θ : ℝ) : aT θ 0 = 0 := by rw [aT, A_zero, inner_zero_left]

theorem bT_gamma (θ : ℝ) : bT θ (π - θ) = 0 := by rw [bT, C_gamma, inner_zero_left]

theorem tipV_teardrop (θ : ℝ) : tipV θ (aT θ) (bT θ) = 0 := by
  rw [tipV, aT_zero, bT_gamma]
  ext i; fin_cases i <;> simp

/-- The data of the teardrop are `e · q + 1` at every time (Lemma 14.1.7). -/
theorem aT_eq_q (h : Teardrop.Angle θ) (t : ℝ) : aT θ t = ⟪Teardrop.q θ t, e1 θ t⟫ + 1 := by
  have : ⟪Teardrop.A θ t - Teardrop.q θ t, e1 θ t⟫ = 1 := by
    rw [inner_sub_e1_eq_W1, ← h.W1_A_self t, Teardrop.A_eq]; simp
  rw [inner_sub_left] at this
  rw [aT]; linarith

theorem bT_eq_q (h : Teardrop.Angle θ) (t : ℝ) : bT θ t = ⟪Teardrop.q θ t, e2 t⟫ + 1 := by
  have : ⟪Teardrop.C θ t - Teardrop.q θ t, e2 t⟫ = 1 := by
    rw [inner_sub_e2_eq_W2, ← h.W2_C_self t, Teardrop.C_eq]; simp
  rw [inner_sub_left] at this
  rw [bT]; linarith

theorem dataA_capT_eq (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataA (capT θ) θ t = aT θ t := by
  rw [dataA_capT h ht, dataA_teardrop h ht, aT_eq_q h]

theorem dataB_capT_eq (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataB (capT θ) t = bT θ t := by
  rw [dataB_capT h ht, dataB_teardrop h ht, bT_eq_q h]

theorem capD_teardrop (h : Teardrop.Angle θ) : capD θ (aT θ) (bT θ) = capT θ := by
  unfold capD capT capII
  congr 1
  refine iInter₂_congr fun t ht => ?_
  rw [dataA_teardrop h ht, dataB_teardrop h ht, aT_eq_q h, bT_eq_q h]

theorem isSmoothCap_teardrop (h0 : π / 2 < θ) (h1 : θ < π) :
    IsSmoothCap θ (aT θ) (bT θ) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  refine ⟨contDiff_aT θ, contDiff_bT θ, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
    ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · rw [aT_eq, show θ + (π - θ) = π by ring, sin_pi, cos_pi, h.Ay_end]; ring
  · rw [bT_eq, sin_zero, cos_zero, h.Cy_zero]; ring
  · rw [deriv_deriv_aT]; simp only [add_sub_cancel]; exact (h.ρA_pos ht.1 ht.2).le
  · rw [deriv_deriv_bT]; simp only [add_sub_cancel]; exact (h.ρC_pos ht.1 ht.2).le
  · rw [AH_aT, tipV_teardrop, A_zero, zero_smul, sub_zero]
  · rw [CH_bT, tipV_teardrop, C_gamma, zero_smul, sub_zero]

theorem rightBdry_subset_teardrop (h : Teardrop.Angle θ) :
    rightBdry θ (aT θ) (bT θ) ⊆ teardrop θ := by
  have h0 : (0 : ℝ²) ∈ teardrop θ := Teardrop.zero_mem_teardrop h.gamma_pos.le
  rw [rightBdry, AH_aT, CH_bT, tipV_teardrop, A_zero, C_gamma, segment_same]
  rintro z ((((⟨u, hu, rfl⟩ | hz) | hz) | ⟨u, hu, rfl⟩))
  · exact C_mem_teardrop θ hu
  · rw [mem_singleton_iff.1 hz]; exact h0
  · rw [mem_singleton_iff.1 hz]; exact h0
  · exact A_mem_teardrop θ hu

/-- **Proposition 17.6.1(a)**: `d_T` is a smooth cap with `ρ₁ = ϱ_A`, `ρ₂ = ϱ_C` and tip
`V = A(0) = C(γ) = 0`; its contacts are the arcs; `K_{d_T} = K_T`, with the data `d_T` on
`[0, γ]`; `K_T` is `T_θ` extended to the left; and `q_{K_T} = q`. -/
theorem prop1761a (h0 : π / 2 < θ) (h1 : θ < π) :
    IsSmoothCap θ (aT θ) (bT θ) ∧
      (∀ t, aT θ t + deriv (deriv (aT θ)) t = Teardrop.ρA θ t) ∧
      (∀ t, bT θ t + deriv (deriv (bT θ)) t = Teardrop.ρC θ t) ∧
      tipV θ (aT θ) (bT θ) = Teardrop.A θ 0 ∧ Teardrop.A θ 0 = Teardrop.C θ (π - θ) ∧
      Teardrop.A θ 0 = 0 ∧
      Tip.AH θ (aT θ) = Teardrop.A θ ∧ Tip.CH (bT θ) = Teardrop.C θ ∧
      capD θ (aT θ) (bT θ) = capT θ ∧
      (∀ t ∈ Icc 0 (π - θ), dataA (capT θ) θ t = aT θ t ∧ dataB (capT θ) t = bT θ t) ∧
      capT θ = {z | ∃ p ∈ teardrop θ, ∃ r : ℝ, 0 ≤ r ∧ z = p - !₂[r, 0]} ∧
      (∀ t ∈ Icc 0 (π - θ), qII (capT θ) θ t = Teardrop.q θ t) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hd := isSmoothCap_teardrop h0 h1
  refine ⟨hd, fun t => by rw [deriv_deriv_aT]; ring, fun t => by rw [deriv_deriv_bT]; ring,
    by rw [tipV_teardrop, A_zero], by rw [A_zero, C_gamma], A_zero θ, AH_aT θ, CH_bT θ,
    capD_teardrop h, fun t ht => ⟨dataA_capT_eq h ht, dataB_capT_eq h ht⟩, ?_,
    fun t ht => qII_capT h ht⟩
  obtain ⟨-, -, -, hEq, hEx, hR, -⟩ := lem1751 h0 h1 hd
  have hT : teardrop θ ⊆ capT θ := fun z hz => (teardrop_subset_capT_sdiff h hz).1
  ext z
  constructor
  · intro hz
    rw [← capD_teardrop h] at hz
    have hz' := hEq ▸ hz
    obtain ⟨P, hP, e⟩ := hEx (z 1) ⟨hz'.1.1, hz'.1.2⟩
    have hx := (hR P hP).2
    have hz0 : z 0 ≤ P 0 := by rw [← hx, e]; exact hz'.2
    refine ⟨P, rightBdry_subset_teardrop h hP, P 0 - z 0, sub_nonneg.2 hz0, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [e]
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact (isCapII_capT h0.le h1).sub_mem (by linarith [pi_pos]) (hT hp) hr

/-! ## Part (b) -/

/-- The outer corner of the teardrop data is `y = q + w` at every time. -/
theorem yH_teardrop (h : Teardrop.Angle θ) (t : ℝ) :
    Tip.yH θ (aT θ) (bT θ) t = Teardrop.q θ t + wII θ t := by
  have hs := h.sin_pos.ne'
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.ge]) h.lt).ne'
  refine eq_of_inner_e1_e2 hs (t := t) ?_ ?_
  · rw [Tip.yH, Tip.yv, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_v2_e1, inner_v1_e1, inner_add_left, inner_wII_e1 hc,
      ← aT_eq_q h]
    field_simp; ring
  · rw [Tip.yH, Tip.yv, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_v2_e2, inner_v1_e2, inner_add_left, inner_wII_e2 hc,
      ← bT_eq_q h]
    field_simp; ring

/-- The velocity of the corner path, `q′ = −ϱ_A v₁ − ϱ_C v₂`. -/
theorem hasDerivAt_q (θ t : ℝ) :
    HasDerivAt (Teardrop.q θ)
      (!₂[-(Teardrop.ρA θ t * cos (θ + t)) - Teardrop.ρC θ t * cos t,
        -(Teardrop.ρA θ t * sin (θ + t)) - Teardrop.ρC θ t * sin t]) t := by
  have := ((Teardrop.hasDerivAt_qx θ t).smul_const (!₂[1, 0] : ℝ²)).add
    ((Teardrop.hasDerivAt_qy θ t).smul_const (!₂[0, 1] : ℝ²))
  have hfun : Teardrop.q θ =
      (fun y => Teardrop.qx θ y • (!₂[1, 0] : ℝ²)) + fun y => Teardrop.qy θ y • (!₂[0, 1] : ℝ²) := by
    funext s
    rw [Teardrop.q_eq]
    ext i; fin_cases i <;> simp
  have hval : (!₂[-(Teardrop.ρA θ t * cos (θ + t)) - Teardrop.ρC θ t * cos t,
      -(Teardrop.ρA θ t * sin (θ + t)) - Teardrop.ρC θ t * sin t] : ℝ²) =
      (-(Teardrop.ρA θ t * cos (θ + t)) - Teardrop.ρC θ t * cos t) • (!₂[1, 0] : ℝ²) +
      (-(Teardrop.ρA θ t * sin (θ + t)) - Teardrop.ρC θ t * sin t) • (!₂[0, 1] : ℝ²) := by
    ext i; fin_cases i <;> simp
  rw [hfun, hval]; exact this

theorem hasDerivAt_yH_teardrop (h : Teardrop.Angle θ) (t : ℝ) :
    HasDerivAt (Tip.yH θ (aT θ) (bT θ))
      (!₂[-(Teardrop.ρA θ t * cos (θ + t)) - Teardrop.ρC θ t * cos t,
        -(Teardrop.ρA θ t * sin (θ + t)) - Teardrop.ρC θ t * sin t] +
        (1 + cos θ)⁻¹ • (v1 θ t + v2 t)) t := by
  rw [show Tip.yH θ (aT θ) (bT θ) = fun t => Teardrop.q θ t + wII θ t from
    funext (yH_teardrop h)]
  exact (hasDerivAt_q θ t).add (hasDerivAt_wII θ t)

theorem fH_teardrop (h : Teardrop.Angle θ) (t : ℝ) :
    Tip.fH θ (aT θ) (bT θ) t = sin θ / (1 + cos θ) - sin θ * Teardrop.ρC θ t := by
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.ge]) h.lt).ne'
  rw [Tip.fH, (hasDerivAt_yH_teardrop h t).deriv, inner_add_left, real_inner_smul_left,
    inner_add_left, inner_v1_e1, inner_v2_e1, inner_eq, e1_zero, e1_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub, add_sub_cancel_right]
  rw [div_eq_inv_mul]
  linear_combination (Teardrop.ρC θ t) * hsθ

theorem gH_teardrop (h : Teardrop.Angle θ) (t : ℝ) :
    Tip.gH θ (aT θ) (bT θ) t = sin θ / (1 + cos θ) - sin θ * Teardrop.ρA θ t := by
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.ge]) h.lt).ne'
  rw [Tip.gH, (hasDerivAt_yH_teardrop h t).deriv, inner_add_left, real_inner_smul_left,
    inner_add_left, inner_v1_e2, inner_v2_e2, inner_eq, e2_zero, e2_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub, add_sub_cancel_right]
  rw [div_eq_inv_mul]
  linear_combination (Teardrop.ρA θ t) * hsθ

/-- At interior times the arm lengths computed from the data of the cap `K_T` are those of
`d_T`. -/
theorem fH_capT (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) :
    Tip.fH θ (dataA (capT θ) θ) (dataB (capT θ)) t = Tip.fH θ (aT θ) (bT θ) t ∧
      Tip.gH θ (dataA (capT θ) θ) (dataB (capT θ)) t = Tip.gH θ (aT θ) (bT θ) t := by
  have hev : Tip.yH θ (dataA (capT θ) θ) (dataB (capT θ)) =ᶠ[nhds t]
      Tip.yH θ (aT θ) (bT θ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [Tip.yH, Tip.yv, dataA_capT_eq h hs, dataB_capT_eq h hs]
  rw [Tip.fH, Tip.fH, Tip.gH, Tip.gH, hev.deriv_eq]
  exact ⟨rfl, rfl⟩

/-- **Proposition 17.6.1(b)**: the arm lengths of `d_T` are `f_T = τ − s ϱ_C`,
`g_T = τ − s ϱ_A` (`τ = s/(1 + c)`), also when computed from the data of `K_T` at interior
times; `f_T, g_T ≤ τ − ℓ` on `[0, γ]` with `ℓ = s ϱ_A(0)`; `q₂` decreases strictly on `[0, γ]`;
and `K_T` satisfies (C). -/
theorem prop1761b (h0 : π / 2 < θ) (h1 : θ < π) :
    (∀ t, Tip.fH θ (aT θ) (bT θ) t = sin θ / (1 + cos θ) - sin θ * Teardrop.ρC θ t ∧
      Tip.gH θ (aT θ) (bT θ) t = sin θ / (1 + cos θ) - sin θ * Teardrop.ρA θ t) ∧
    (∀ t ∈ Ioo 0 (π - θ),
      Tip.fH θ (dataA (capT θ) θ) (dataB (capT θ)) t = Tip.fH θ (aT θ) (bT θ) t ∧
      Tip.gH θ (dataA (capT θ) θ) (dataB (capT θ)) t = Tip.gH θ (aT θ) (bT θ) t) ∧
    (∀ t ∈ Icc 0 (π - θ),
      Tip.fH θ (aT θ) (bT θ) t ≤ sin θ / (1 + cos θ) - Teardrop.edgeLength θ ∧
      Tip.gH θ (aT θ) (bT θ) t ≤ sin θ / (1 + cos θ) - Teardrop.edgeLength θ) ∧
    StrictAntiOn (fun t => qII (capT θ) θ t 1) (Icc 0 (π - θ)) ∧
    CondC (capT θ) θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := h.sin_pos
  refine ⟨fun t => ⟨fH_teardrop h t, gH_teardrop h t⟩, fun t ht => fH_capT h ht,
    fun t ht => ?_, ?_, ?_⟩
  · rw [fH_teardrop h, gH_teardrop h, Teardrop.edgeLength]
    have hC := h.ρC_ge_zero ht.1 ht.2
    have hA := h.ρA_ge_zero ht.1 ht.2
    constructor <;> nlinarith
  · have hanti : StrictAntiOn (Teardrop.qy θ) (Icc 0 (π - θ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun x _ => (Teardrop.hasDerivAt_qy θ x).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(Teardrop.hasDerivAt_qy θ x).deriv]
      have r1 := h.ρA_pos hx.1.le hx.2.le
      have r2 := h.ρC_pos hx.1.le hx.2.le
      have s1 : 0 < sin (θ + x) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hx.1, pi_pos]) (by linarith [hx.2])
      have s2 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
      nlinarith [mul_pos r1 s1, mul_pos r2 s2]
    intro a ha b hb hab
    simp only
    rw [qII_capT h ha, qII_capT h hb, Teardrop.q_eq, Teardrop.q_eq]
    simpa using hanti ha hb hab
  · intro t ht _
    rw [qII_capT h ht]
    have hq := h.q_mem_teardrop ht
    rw [← Teardrop.q_eq] at hq
    exact (teardrop_subset_capT_sdiff h hq).1

end AngledSofa.Obtuse.P1761
