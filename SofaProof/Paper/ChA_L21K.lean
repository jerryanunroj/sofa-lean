import SofaProof.Paper.ChA_L21

/-!
# Lemma A.2.1 in the printed variable `κ`

`LA21.lemmaA21` states Lemma A.2.1 in the variable `d = f(φ) - τ = s u` instead of the printed
initial displacement `κ`. This file states and proves the lemma in the variable `κ` itself.

## The displacement `κ` (Proposition 10.2.2)

Proposition 10.2.2 writes the middle arm on phases II–III as
`f_m(t) = 1/s + E_k(t)/s² + κ e^{kt}` with `E_k(t) = ∫_0^t e^{kx} dx`, `k = cot θ`, and
`F_m = (f_m - τ)/s`, `τ = tan(θ/2)`. We define these literally (`EkA`, `fmA`) and set
`dK θ φ κ = f_m(φ) - τ = s u` (`u = F(φ) = F_m(φ)`). The bridge `midArm_dK` shows that the arm
used by the closed forms of the repository, started at `φ` with value `dK θ φ κ`, is exactly
`f_m(t) - τ` for all `t`; so the residuals `P, T, N` of Lemma A.2.1 as functions of
`(κ, φ, ψ)` are `PK = Pres ∘ dK`, `TK = TC ∘ dK`, `NK = NC ∘ dK`, and `u, v, h, m` are
`uA, vA, hgap, mA` at `d = dK θ φ κ`.

## The tests (A.1) in `κ`

The derivatives `P_κ`, `𝒱_T = ∂_κ T` and `𝒱_D = ∂_κ (c T - s N)` (`W_D = cT - sN`,
`𝒱 = ∂_κ W`) enter `lemmaA21_kappa` as genuine derivatives in `κ` (`HasDerivAt` hypotheses), and
the three tests (A.1) are stated in them, as printed. Their values exist and are computed in
`hasDerivAt_PK_kappa`, `hasDerivAt_TK_kappa`, `hasDerivAt_VD_kappa`: each is `e^{kφ}` times the
corresponding `d`-derivative. The proof reduces to `LA21.lemmaA21` (the tests are homogeneous in
these derivatives, and `d ↦ κ` is an affine bijection with positive slope at fixed `φ`).
-/

noncomputable section

namespace AngledSofa.Paper.LA21K

open MeasureTheory Real intervalIntegral Set Filter Topology FivePhase AngledSofa.Paper.LA21

/-- `E_k(t) = ∫_0^t e^{kx} dx` with `k = cot θ` (Proposition 10.2.2). -/
def EkA (θ t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, exp (cos θ / sin θ * x)

/-- The middle arm of Proposition 10.2.2 with initial displacement `κ`:
`f_m(t) = 1/s + E_k(t)/s² + κ e^{kt}`. -/
def fmA (θ κ t : ℝ) : ℝ := 1 / sin θ + EkA θ t / sin θ ^ 2 + κ * exp (cos θ / sin θ * t)

/-- The initial value `d = f(φ) - τ = s u` (with `u = F(φ) = F_m(φ)`) as a function of `κ`. -/
def dK (θ φ κ : ℝ) : ℝ := fmA θ κ φ - tan (θ / 2)

/-- The continuity residual `P` of Lemma A.2.1 in the variables `(φ, ψ, κ)`. -/
def PK (θ φ ψ κ : ℝ) : ℝ := Pres θ φ ψ (dK θ φ κ)
/-- The residual `T = Im W` of Lemma A.2.1 in the variables `(φ, ψ, κ)`. -/
def TK (θ φ ψ κ : ℝ) : ℝ := TC θ φ ψ (dK θ φ κ)
/-- The residual `N = Re W` of Lemma A.2.1 in the variables `(φ, ψ, κ)`. -/
def NK (θ φ ψ κ : ℝ) : ℝ := NC θ φ ψ (dK θ φ κ)
/-- `u = F(φ)` in the variables `(φ, κ)`. -/
def uKap (θ φ κ : ℝ) : ℝ := uA θ (dK θ φ κ)
/-- `v = F(χ)` in the variables `(φ, ψ, κ)`. -/
def vKap (θ φ ψ κ : ℝ) : ℝ := vA θ φ ψ (dK θ φ κ)
/-- `h = 1 - F(ψ)` in the variables `(φ, ψ, κ)`. -/
def hKap (θ φ ψ κ : ℝ) : ℝ := hgap θ φ ψ (dK θ φ κ)
/-- `m = v sin χ + ½ u sin φ` in the variables `(φ, ψ, κ)`. -/
def mKap (θ φ ψ κ : ℝ) : ℝ := mA θ φ ψ (dK θ φ κ)

/-! ## The bridge to the arm of the closed forms -/

theorem mul_EkA (θ t : ℝ) : cos θ / sin θ * EkA θ t = exp (cos θ / sin θ * t) - 1 := by
  set k := cos θ / sin θ
  rw [EkA, ← intervalIntegral.integral_const_mul]
  have h : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => exp (k * x)) (k * exp (k * x)) x :=
    fun x _ => by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).exp
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem F0_zero_eq_EkA (θ t : ℝ) : F0 θ 0 t = EkA θ t := by
  rw [F0, linODE_def, mul_zero, zero_add, EkA]
  have := intervalIntegral.integral_comp_sub_left (fun y => exp (cos θ / sin θ * y)) t
    (a := 0) (b := t)
  simp only [sub_self, sub_zero] at this
  rw [← this]
  simp

/-- **The arm of Proposition 10.2.2.** For `sin θ ≠ 0`, the arm `midArm` of the closed forms,
started at `φ` with value `d = dK θ φ κ = f_m(φ) - τ`, is `f_m(t) - τ = s F_m(t)` for every `t`.
Hence `PK, TK, NK, uKap, vKap, hKap, mKap` are the printed quantities of Lemma A.2.1 as
functions of `κ`. -/
theorem midArm_dK {θ : ℝ} (hs : sin θ ≠ 0) (φ κ t : ℝ) :
    midArm θ φ (dK θ φ κ) t = fmA θ κ t - tan (θ / 2) := by
  set k := cos θ / sin θ with hk
  have hsplit := F0_split θ 0 φ t
  rw [F0_zero_eq_EkA, F0_zero_eq_EkA] at hsplit
  have h1 := mul_EkA θ φ
  have h2 := mul_EkA θ t
  have hexp : exp (k * (t - φ)) * exp (k * φ) = exp (k * t) := by
    rw [← exp_add]; ring_nf
  have hτ : 1 / sin θ - tan (θ / 2) = k := by
    rw [tan_half_eq hs, hk]; field_simp; ring
  have hss : 1 / sin θ ^ 2 - 1 = k ^ 2 := by
    rw [hk]; field_simp; linear_combination (-1) * sin_sq_add_cos_sq θ
  rw [midArm, ← hk]
  -- `F0 θ φ t = E_k(t) - e^{k(t-φ)} E_k(φ)`
  have hF : F0 θ φ t = EkA θ t - exp (k * (t - φ)) * EkA θ φ := by linarith
  rw [hF, dK, fmA, fmA, ← hk]
  -- `1/s - τ + E (1/s² - 1) = k e^{k·}`
  have key : ∀ y, 1 / sin θ + EkA θ y / sin θ ^ 2 - tan (θ / 2) - EkA θ y = k * exp (k * y) := by
    intro y
    have hy := mul_EkA θ y
    rw [← hk] at hy
    have : 1 / sin θ + EkA θ y / sin θ ^ 2 - tan (θ / 2) - EkA θ y =
        (1 / sin θ - tan (θ / 2)) + EkA θ y * (1 / sin θ ^ 2 - 1) := by ring
    rw [this, hτ, hss]
    linear_combination k * hy
  have kφ := key φ
  have kt := key t
  linear_combination exp (k * (t - φ)) * kφ - kt + (k + κ) * hexp

/-! ## The `κ`-derivatives -/

theorem dK_eq (θ φ κ : ℝ) : dK θ φ κ = dK θ φ 0 + κ * exp (cos θ / sin θ * φ) := by
  simp only [dK, fmA]; ring

theorem hasDerivAt_dK (θ φ κ : ℝ) :
    HasDerivAt (fun κ => dK θ φ κ) (exp (cos θ / sin θ * φ)) κ := by
  have e : (fun κ => dK θ φ κ) = fun κ => dK θ φ 0 + κ * exp (cos θ / sin θ * φ) :=
    funext fun κ => dK_eq θ φ κ
  rw [e]
  simpa using ((hasDerivAt_id κ).mul_const (exp (cos θ / sin θ * φ))).const_add (dK θ φ 0)

/-- `P_κ = e^{kφ} (sin χ - B sin φ)`. -/
theorem hasDerivAt_PK_kappa (θ φ ψ κ : ℝ) :
    HasDerivAt (fun κ => PK θ φ ψ κ) (slopeP θ φ ψ * exp (cos θ / sin θ * φ)) κ :=
  (hasDerivAt_Pres_d θ φ ψ (dK θ φ κ)).comp κ (hasDerivAt_dK θ φ κ)

/-- `𝒱_T = ∂_κ T = e^{kφ} T_d`. -/
theorem hasDerivAt_TK_kappa (θ φ ψ κ : ℝ) :
    HasDerivAt (fun κ => TK θ φ ψ κ) (TdOf θ φ ψ * exp (cos θ / sin θ * φ)) κ :=
  (hasDerivAt_TC_d θ φ ψ (dK θ φ κ)).comp κ (hasDerivAt_dK θ φ κ)

/-- `𝒱_N = ∂_κ N = e^{kφ} N_d`. -/
theorem hasDerivAt_NK_kappa (θ φ ψ κ : ℝ) :
    HasDerivAt (fun κ => NK θ φ ψ κ) (NdOf θ φ ψ * exp (cos θ / sin θ * φ)) κ :=
  (hasDerivAt_NC_d θ φ ψ (dK θ φ κ)).comp κ (hasDerivAt_dK θ φ κ)

/-- `𝒱_D = ∂_κ (c T - s N) = e^{kφ} (c T_d - s N_d)`. -/
theorem hasDerivAt_VD_kappa (θ φ ψ κ : ℝ) :
    HasDerivAt (fun κ => cos θ * TK θ φ ψ κ - sin θ * NK θ φ ψ κ)
      ((cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) * exp (cos θ / sin θ * φ)) κ := by
  refine (((hasDerivAt_TK_kappa θ φ ψ κ).const_mul (cos θ)).sub
    ((hasDerivAt_NK_kappa θ φ ψ κ).const_mul (sin θ))).congr_deriv ?_
  ring

theorem differentiable_EkA (θ : ℝ) : Differentiable ℝ (EkA θ) := fun t =>
  (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt.differentiableAt

theorem dK_inv (θ φ d : ℝ) :
    dK θ φ ((d - dK θ φ 0) * exp (-(cos θ / sin θ * φ))) = d := by
  rw [dK_eq, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]; ring

/-! ## Lemma A.2.1 -/

/-- **Lemma A.2.1** (Crossing in the Gerver order), in the printed variables `(κ, φ, ψ)`. Let
`0 < θ < π` and `0 < φ₀ < ψ₀ ≤ θ / 2`. At a zero of `P, W = N + iT` (closed forms read
regardless of whether the candidate is a cap), with `κ` the initial displacement of
Proposition 10.2.2, suppose `u, v, h > 0` and, with `P_κ`, `𝒱_T`, `𝒱_D` the `κ`-derivatives of
`P`, `T` and `W_D = cT - sN`, the tests (A.1)
`s v P_κ > m 𝒱_T`, `u sin σ < v sin L`, `𝒱_D + (u / v) 𝒱_T < 0` (`σ = φ + ψ`, `L = θ - σ`).
Then `P = T = 0` locally determines `κ, φ` as functions `K(ψ)`, `Φ(ψ)` of `ψ`, differentiable at
`ψ₀` (every solution of `P = T = 0` near `(φ₀, ψ₀)`, for any `κ`, lies on this curve), and `N`
has strictly positive derivative along this curve. In particular the zero is simple. -/
theorem lemmaA21_kappa {θ φ₀ ψ₀ κ₀ Pκ VT VD : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (hφ : 0 < φ₀)
    (hφψ : φ₀ < ψ₀) (hψ : ψ₀ ≤ θ / 2)
    (hP : PK θ φ₀ ψ₀ κ₀ = 0) (hT : TK θ φ₀ ψ₀ κ₀ = 0) (hN : NK θ φ₀ ψ₀ κ₀ = 0)
    (hu : 0 < uKap θ φ₀ κ₀) (hv : 0 < vKap θ φ₀ ψ₀ κ₀) (hh : 0 < hKap θ φ₀ ψ₀ κ₀)
    (hPκ : HasDerivAt (fun κ => PK θ φ₀ ψ₀ κ) Pκ κ₀)
    (hVT : HasDerivAt (fun κ => TK θ φ₀ ψ₀ κ) VT κ₀)
    (hVD : HasDerivAt (fun κ => cos θ * TK θ φ₀ ψ₀ κ - sin θ * NK θ φ₀ ψ₀ κ) VD κ₀)
    (ht1 : mKap θ φ₀ ψ₀ κ₀ * VT < sin θ * vKap θ φ₀ ψ₀ κ₀ * Pκ)
    (ht2 : uKap θ φ₀ κ₀ * sin (φ₀ + ψ₀) < vKap θ φ₀ ψ₀ κ₀ * sin (θ - (φ₀ + ψ₀)))
    (ht3 : VD + uKap θ φ₀ κ₀ / vKap θ φ₀ ψ₀ κ₀ * VT < 0) :
    ∃ ε > 0, ∃ Φ K : ℝ → ℝ, Φ ψ₀ = φ₀ ∧ K ψ₀ = κ₀ ∧
      DifferentiableAt ℝ Φ ψ₀ ∧ DifferentiableAt ℝ K ψ₀ ∧
      (∀ ψ, |ψ - ψ₀| < ε → PK θ (Φ ψ) ψ (K ψ) = 0 ∧ TK θ (Φ ψ) ψ (K ψ) = 0) ∧
      (∀ φ ψ κ, |φ - φ₀| < ε → |ψ - ψ₀| < ε → PK θ φ ψ κ = 0 → TK θ φ ψ κ = 0 →
        φ = Φ ψ ∧ κ = K ψ) ∧
      ∃ N' : ℝ, HasDerivAt (fun ψ => NK θ (Φ ψ) ψ (K ψ)) N' ψ₀ ∧ 0 < N' := by
  set k := cos θ / sin θ with hk
  have he : 0 < exp (k * φ₀) := exp_pos _
  -- the `κ`-derivatives are `e^{kφ₀}` times the `d`-derivatives
  have ePκ : Pκ = slopeP θ φ₀ ψ₀ * exp (k * φ₀) := hPκ.unique (hasDerivAt_PK_kappa θ φ₀ ψ₀ κ₀)
  have eVT : VT = TdOf θ φ₀ ψ₀ * exp (k * φ₀) := hVT.unique (hasDerivAt_TK_kappa θ φ₀ ψ₀ κ₀)
  have eVD : VD = (cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) * exp (k * φ₀) :=
    hVD.unique (hasDerivAt_VD_kappa θ φ₀ ψ₀ κ₀)
  set d₀ := dK θ φ₀ κ₀ with hd₀
  have ht1' : mA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀ < sin θ * vA θ φ₀ ψ₀ d₀ * slopeP θ φ₀ ψ₀ := by
    have h : (mA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀) * exp (k * φ₀) <
        (sin θ * vA θ φ₀ ψ₀ d₀ * slopeP θ φ₀ ψ₀) * exp (k * φ₀) := by
      have := ht1; rw [ePκ, eVT] at this; simp only [mKap, vKap] at this; linarith
    exact lt_of_mul_lt_mul_right h he.le
  have ht3' : (cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) +
      uA θ d₀ / vA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀ < 0 := by
    have h : ((cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) +
        uA θ d₀ / vA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀) * exp (k * φ₀) < 0 := by
      have := ht3; rw [eVD, eVT] at this; simp only [uKap, vKap] at this; linarith
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc he.le]
  obtain ⟨ε, hε, Φ, D, hΦ0, hD0, hΦd, hDd, hcurve, huniq, N', hN', hpos⟩ :=
    lemmaA21 hθ0 hθπ hφ hφψ hψ hP hT hN hu hv hh ht1' ht2 ht3'
  set K : ℝ → ℝ := fun ψ => (D ψ - dK θ (Φ ψ) 0) * exp (-(k * Φ ψ)) with hK
  have hdK : ∀ ψ, dK θ (Φ ψ) (K ψ) = D ψ := fun ψ => dK_inv θ (Φ ψ) (D ψ)
  have hE := differentiable_EkA θ
  refine ⟨ε, hε, Φ, K, hΦ0, ?_, hΦd, ?_, ?_, ?_, N', ?_, hpos⟩
  · simp only [hK, hΦ0, hD0]
    rw [dK_eq θ φ₀ κ₀, add_sub_cancel_left, mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
      mul_one]
  · have h0 : DifferentiableAt ℝ (fun ψ => dK θ (Φ ψ) 0) ψ₀ := by
      simp only [dK, fmA]
      fun_prop
    exact (hDd.sub h0).mul (by fun_prop)
  · intro ψ hψ'
    simp only [PK, TK, hdK]
    exact hcurve ψ hψ'
  · intro φ ψ κ h1 h2 h3 h4
    obtain ⟨rfl, hd⟩ := huniq φ ψ (dK θ φ κ) h1 h2 h3 h4
    refine ⟨rfl, ?_⟩
    simp only [hK, ← hd]
    rw [dK_eq θ (Φ ψ) κ, add_sub_cancel_left, mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
      mul_one]
  · have e : (fun ψ => NK θ (Φ ψ) ψ (K ψ)) = fun ψ => NC θ (Φ ψ) ψ (D ψ) := by
      funext ψ; simp only [NK, hdK]
    rw [e]; exact hN'

end AngledSofa.Paper.LA21K
