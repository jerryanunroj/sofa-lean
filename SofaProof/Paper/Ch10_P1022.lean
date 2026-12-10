import SofaProof.Paper.Ch10_P1031G

/-!
# Proposition 10.2.2: arm propagation

**Proposition 10.2.2 (Arm propagation).** Every five-phase cap satisfies `g(t) = f(θ − t)`.
Extend the equation for `f` on phases II–III back to time zero and denote its value there by
`1/s + κ`. Write `E_k(t) = ∫_0^t e^{kx} dx = t ex(kt)`, `f_m(t) = 1/s + E_k(t)/s² + κ e^{kt}`,
`F_m = (f_m − τ)/s`. Then the five phases are given by
I: `f(t) = (1 + cos t)/(2s) + λ sin t`, `g = s f' − c f`; II–III: `f = f_m`;
IV: `f(t) = f_m(t) + δ(t − θ + ψ)`; V: `f(t) = s f_I'(θ − t) − c f_I(θ − t)`, where
`δ(z) = (1/2) ∫_0^z e^{k(z−x)} (F_m(ψ − x) − 1) dx` (10.2). Continuity at `φ` and `θ − φ`
gives two linear equations for `κ, λ`. The formulas include `k = 0`, when `E_0(t) = t`.

## Formalization

Chapter 10 works at `0 < θ ≤ π/2` (so `k = cot θ ≥ 0`, and `θ = π/2`, `k = 0`, is included).
A five-phase cap with parameters `(φ, ψ)`, `0 < φ < ψ < θ/2` (Definition 10.2.1), is described
through its two arms by `Paper.FiveArms θ φ ψ f g`: continuous arms on `[0, θ]`, no end edges
(`f(0) = g(θ) = 1/s`), and the arm equations (10.1) with the printed density table in the
interior of each phase. No symmetry is assumed.

* `Paper.FiveArms.symm`: the forced symmetry `g(t) = f(θ − t)`, by the printed argument
  (`Paper.p1022_defect_zero`: the defect `h` is `b* sin t` on phase I, `h' = kh` on II–III,
  `h' = kh − h(θ − t)/(2s)` on IV, and `(ψ − φ)/(2s) < 1` forces `b* = 0`).
* `Paper.prop1022`: the symmetry and the five printed formulas, with `E_k = p1022E`,
  `f_m = p1022Fm`, `δ = p1022Delta` (as printed, through the integral (10.2)), `κ = p1022Kappa`,
  the two linear continuity equations, `λ = FivePhase.lamOf θ φ ψ`, and `f = fivePhaseArm θ φ ψ λ`
  on `[0, θ]` (the specification's arm, written by variation of constants).
* `Paper.fiveArms_of_junction`: conversely, the formulas with a continuous arm define a
  five-phase cap.
* `Paper.prop1022_existsUnique`: for every cut pair there is exactly one five-phase cap (its arms
  on `[0, θ]`), the one with `λ = lamOf θ φ ψ`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology FiveSofa FivePhase

/-! ### Calculus helpers -/

/-- A function with zero derivative on `(a, b)`, continuous on `[a, b]`, is constant there. -/
theorem p1022_const {P : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn P (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt P 0 x) : ∀ x ∈ Icc a b, P x = P a := by
  intro x hx
  have h1 := monotoneOn_Icc_of_deriv hc hd (fun _ _ => le_rfl)
  have h2 := antitoneOn_Icc_of_deriv hc hd (fun _ _ => le_rfl)
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  exact le_antisymm (h2 ha hx hx.1) (h1 ha hx hx.1)

theorem p1022_hasDerivAt_exp_neg (k t : ℝ) :
    HasDerivAt (fun t => exp (-(k * t))) (exp (-(k * t)) * -k) t := by
  simpa using (((hasDerivAt_id' t).const_mul k).neg).exp

/-- Uniqueness for the linear equation `u' = k u + r` on `[a, b]`. -/
theorem p1022_lin_unique {k a b : ℝ} {r u v : ℝ → ℝ}
    (cu : ContinuousOn u (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (k * u t + r t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (k * v t + r t) t) (h0 : u a = v a) :
    ∀ t ∈ Icc a b, u t = v t := by
  set P : ℝ → ℝ := fun t => (u t - v t) * exp (-(k * t)) with hPdef
  have hP : ∀ t ∈ Ioo a b, HasDerivAt P 0 t := fun t ht =>
    (((du t ht).sub (dv t ht)).mul (p1022_hasDerivAt_exp_neg k t)).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  intro t ht
  have := p1022_const (P := P) ((cu.sub cv).mul (by fun_prop)) hP t ht
  simp only [P, h0, sub_self, zero_mul] at this
  have := (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  linarith

/-- The analytic core of the forced symmetry in Proposition 10.2.2: the defect `h` from the
reflected pair vanishes. On phase I it is `b sin t`, on phase V `−b sin t`; on phases II–III
`h' = k h`; on phase IV `h'(t) = k h(t) − h(θ − t)/(2s)`. -/
theorem p1022_defect_zero {θ φ ψ k s b : ℝ} {h : ℝ → ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (hφ : 0 < φ) (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hθ : θ < π) (hj : ψ - φ < 2 * s)
    (hc : ContinuousOn h (Icc 0 θ))
    (hI : ∀ t ∈ Icc 0 φ, h t = b * sin t)
    (hV : ∀ t ∈ Icc (θ - φ) θ, h t = -(b * sin t))
    (hmid : ∀ t ∈ Ioo φ ψ ∪ Ioo ψ (θ - ψ), HasDerivAt h (k * h t) t)
    (hIV : ∀ t ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt h (k * h t - h (θ - t) / (2 * s)) t) :
    ∀ t ∈ Icc 0 θ, h t = 0 := by
  have hφθψ : φ < θ - ψ := by linarith
  have hθψχ : θ - ψ < θ - φ := by linarith
  have hχθ : θ - φ < θ := by linarith
  have hsub : ∀ {a c : ℝ}, 0 ≤ a → c ≤ θ → ContinuousOn h (Icc a c) := fun ha hc' =>
    hc.mono fun x hx => ⟨ha.trans hx.1, hx.2.trans hc'⟩
  set P : ℝ → ℝ := fun t => h t * exp (-(k * t)) with hPdef
  have hPc : ∀ {a c : ℝ}, 0 ≤ a → c ≤ θ → ContinuousOn P (Icc a c) := fun ha hc' =>
    (hsub ha hc').mul (by fun_prop)
  -- `P` is constant on phases II–III
  have hPmid : ∀ t ∈ Icc φ (θ - ψ), P t = P φ := by
    have hd : ∀ x ∈ Ioo φ ψ ∪ Ioo ψ (θ - ψ), HasDerivAt P 0 x := fun x hx =>
      ((hmid x hx).mul (p1022_hasDerivAt_exp_neg k x)).congr_deriv (by ring)
    have e1 := p1022_const (P := P) (a := φ) (b := ψ) (hPc hφ.le (by linarith))
      fun x hx => hd x (Or.inl hx)
    have e2 := p1022_const (P := P) (a := ψ) (b := θ - ψ) (hPc (by linarith) (by linarith))
      fun x hx => hd x (Or.inr hx)
    intro t ht
    rcases le_total t ψ with h' | h'
    · exact e1 t ⟨ht.1, h'⟩
    · exact (e2 t ⟨h', ht.2⟩).trans (e1 ψ ⟨hφψ.le, le_rfl⟩)
  set A0 := h φ with hA0def
  have hA0 : A0 = b * sin φ := hI φ ⟨hφ.le, le_rfl⟩
  have hχ : h (θ - φ) = -(b * sin (θ - φ)) := hV (θ - φ) ⟨le_rfl, hχθ.le⟩
  have hPφ : P φ = A0 * exp (-(k * φ)) := rfl
  -- the reflected values on phase IV
  have hrefl : ∀ t ∈ Icc (θ - ψ) (θ - φ),
      h (θ - t) = A0 * exp (-(k * φ)) * exp (k * (θ - t)) := by
    intro t ht
    have := hPmid (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hPφ] at this
    have e : exp (-(k * (θ - t))) * exp (k * (θ - t)) = 1 := by rw [← exp_add]; simp
    calc h (θ - t) = h (θ - t) * exp (-(k * (θ - t))) * exp (k * (θ - t)) := by
          rw [mul_assoc, e, mul_one]
      _ = _ := by rw [show h (θ - t) * exp (-(k * (θ - t))) = P (θ - t) from rfl, this]
  -- the comparison function on phase IV
  set Q : ℝ → ℝ := fun t => A0 * P t + A0 ^ 2 * exp (-(k * φ)) * (t - (θ - ψ)) / (2 * s)
    with hQdef
  have hQ : MonotoneOn Q (Icc (θ - ψ) (θ - φ)) := by
    refine monotoneOn_Icc_of_deriv (f' := fun t => (A0 ^ 2 * exp (-(k * φ)) -
        A0 * h (θ - t) * exp (-(k * t))) / (2 * s))
      ((continuousOn_const.mul (hPc (by linarith) hχθ.le)).add (by fun_prop))
      (fun t ht => ?_) (fun t ht => ?_)
    · have h1 := ((hIV t ht).mul (p1022_hasDerivAt_exp_neg k t)).const_mul A0
      have h2 := (((hasDerivAt_id' t).sub_const (θ - ψ)).const_mul
        (A0 ^ 2 * exp (-(k * φ)))).div_const (2 * s)
      refine (h1.add h2).congr_deriv ?_
      field_simp
      ring
    · rw [hrefl t ⟨ht.1.le, ht.2.le⟩]
      have e : exp (k * (θ - t)) * exp (-(k * t)) ≤ 1 := by
        rw [← exp_add]; apply exp_le_one_iff.2
        nlinarith [ht.1]
      have h0 : 0 ≤ A0 ^ 2 * exp (-(k * φ)) := by positivity
      have : A0 * (A0 * exp (-(k * φ)) * exp (k * (θ - t))) * exp (-(k * t)) ≤
          A0 ^ 2 * exp (-(k * φ)) := by
        have := mul_le_mul_of_nonneg_left e h0
        nlinarith
      apply div_nonneg _ (by positivity)
      linarith
  have hQle := hQ ⟨le_rfl, hθψχ.le⟩ ⟨hθψχ.le, le_rfl⟩ hθψχ.le
  have hQa : Q (θ - ψ) = A0 ^ 2 * exp (-(k * φ)) := by
    simp only [Q, hPmid (θ - ψ) ⟨hφθψ.le, le_rfl⟩, hPφ, sub_self, mul_zero, zero_div, add_zero]
    ring
  have hQb : Q (θ - φ) = -(b ^ 2 * sin φ * sin (θ - φ) * exp (-(k * (θ - φ)))) +
      A0 ^ 2 * exp (-(k * φ)) * (ψ - φ) / (2 * s) := by
    simp only [Q, P, hχ]
    rw [hA0]
    ring
  rw [hQa, hQb] at hQle
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA0z : A0 = 0 := by
    have e0 : 0 < exp (-(k * φ)) := exp_pos _
    have hfrac : (ψ - φ) / (2 * s) < 1 := (div_lt_one (by positivity)).2 hj
    have h3 : 0 ≤ b ^ 2 * sin φ * sin (θ - φ) * exp (-(k * (θ - φ))) := by positivity
    have e1 : A0 ^ 2 * exp (-(k * φ)) * (ψ - φ) / (2 * s) =
        A0 ^ 2 * exp (-(k * φ)) * ((ψ - φ) / (2 * s)) := by ring
    have h4 : A0 ^ 2 * exp (-(k * φ)) * (1 - (ψ - φ) / (2 * s)) ≤ 0 := by nlinarith
    have h5 : A0 ^ 2 * exp (-(k * φ)) ≤ 0 := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_pos hc' (sub_pos.2 hfrac)]
    have h6 : A0 ^ 2 ≤ 0 := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_pos hc' e0]
    nlinarith [sq_nonneg A0]
  have hb : b = 0 := by
    rw [hA0] at hA0z; exact (mul_eq_zero.1 hA0z).resolve_right hsφ.ne'
  have hP0 : P φ = 0 := by rw [hPφ, hA0z, zero_mul]
  intro t ht
  rcases le_total t φ with h1 | h1
  · rw [hI t ⟨ht.1, h1⟩, hb, zero_mul]
  rcases le_total t (θ - ψ) with h2 | h2
  · have := hPmid t ⟨h1, h2⟩
    rw [hP0] at this
    exact (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  rcases le_total t (θ - φ) with h3 | h3
  · have hd : ∀ x ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt P 0 x := by
      intro x hx
      have hx' := (hIV x hx).mul (p1022_hasDerivAt_exp_neg k x)
      rw [hrefl x ⟨hx.1.le, hx.2.le⟩, hA0z] at hx'
      exact hx'.congr_deriv (by ring)
    have := p1022_const (P := P) (hPc (by linarith) hχθ.le) hd t ⟨h2, h3⟩
    rw [hPmid (θ - ψ) ⟨hφθψ.le, le_rfl⟩, hP0] at this
    exact (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  · rw [hV t ⟨h3, ht.2⟩, hb, zero_mul, neg_zero]

/-- Uniqueness for the phase-I system `f' = (g + c f)/s`, `g' = 1/2 − (f + c g)/s`,
`f(0) = 1/s` on `[0, a]`: the solution is `(fI λ, gI λ)` with `λ = (g(0) + c/s)/s`. -/
theorem p1022_phaseI {θ a : ℝ} (hs : sin θ ≠ 0) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 a)) (cg : ContinuousOn g (Icc 0 a))
    (df : ∀ t ∈ Ioo 0 a, HasDerivAt f ((g t + cos θ * f t) / sin θ) t)
    (dg : ∀ t ∈ Ioo 0 a, HasDerivAt g (1 / 2 - (f t + cos θ * g t) / sin θ) t)
    (f0 : f 0 = 1 / sin θ) :
    ∀ t ∈ Icc 0 a, f t = fI θ ((g 0 + cos θ / sin θ) / sin θ) t ∧
      g t = gI θ ((g 0 + cos θ / sin θ) / sin θ) t := by
  set lam := (g 0 + cos θ / sin θ) / sin θ
  set h : ℝ → ℝ := fun t => f t - fI θ lam t
  set j : ℝ → ℝ := fun t => g t - gI θ lam t
  have hh : ∀ t ∈ Ioo 0 a, HasDerivAt h ((j t + cos θ * h t) / sin θ) t := fun t ht =>
    ((df t ht).sub ((hasDerivAt_fI_ode hs lam t))).congr_deriv (by simp only [h, j]; ring)
  have hj : ∀ t ∈ Ioo 0 a, HasDerivAt j (-(h t + cos θ * j t) / sin θ) t := fun t ht =>
    ((dg t ht).sub ((hasDerivAt_gI_ode hs lam t))).congr_deriv (by simp only [h, j]; ring)
  have ch : ContinuousOn h (Icc 0 a) := cf.sub (by unfold fI; fun_prop)
  have cj : ContinuousOn j (Icc 0 a) := cg.sub (by unfold gI; fun_prop)
  -- two conserved quantities
  set W : ℝ → ℝ := fun t => h t * sin (θ - t) - j t * sin t
  set V : ℝ → ℝ := fun t => h t * cos (θ - t) + j t * cos t
  have hW : ∀ t ∈ Ioo 0 a, HasDerivAt W 0 t := by
    intro t ht
    have e1 : HasDerivAt (fun t => sin (θ - t)) (-cos (θ - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub θ).sin
    refine (((hh t ht).mul e1).sub ((hj t ht).mul (hasDerivAt_sin t))).congr_deriv ?_
    field_simp
    simp only [sin_sub, cos_sub]
    linear_combination (-(f t - fI θ lam t) * sin t) * sin_sq_add_cos_sq θ
  have hV : ∀ t ∈ Ioo 0 a, HasDerivAt V 0 t := by
    intro t ht
    have e1 : HasDerivAt (fun t => cos (θ - t)) (sin (θ - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub θ).cos
    refine (((hh t ht).mul e1).add ((hj t ht).mul (hasDerivAt_cos t))).congr_deriv ?_
    field_simp
    simp only [sin_sub, cos_sub]
    linear_combination (h t * cos t) * sin_sq_add_cos_sq θ
  have h0 : h 0 = 0 := by simp only [h, f0, fI_zero, sub_self]
  have j0 : j 0 = 0 := by
    simp only [j, gI_zero, lam]; field_simp; ring
  intro t ht
  have eW := p1022_const (P := W) ((ch.mul (by fun_prop)).sub (cj.mul (by fun_prop))) hW t ht
  have eV := p1022_const (P := V) ((ch.mul (by fun_prop)).add (cj.mul (by fun_prop))) hV t ht
  simp only [W, V, h0, j0, sin_zero, cos_zero, zero_mul, mul_zero, sub_zero, add_zero] at eW eV
  have e1 : h t * sin θ = 0 := by
    have : h t * sin θ = cos t * (h t * sin (θ - t) - j t * sin t) +
        sin t * (h t * cos (θ - t) + j t * cos t) := by
      simp only [sin_sub, cos_sub]; linear_combination (h t * sin θ) * (sin_sq_add_cos_sq t).symm
    rw [this, eW, eV]; ring
  have hz : h t = 0 := (mul_eq_zero.1 e1).resolve_right hs
  have e2 : j t = 0 := by
    rw [hz] at eW eV
    have : j t = -(sin t * (0 * sin (θ - t) - j t * sin t)) +
        cos t * (0 * cos (θ - t) + j t * cos t) := by
      linear_combination (j t) * (sin_sq_add_cos_sq t).symm
    rw [this, eW, eV]; ring
  exact ⟨by simpa [h, sub_eq_zero] using hz, by simpa [j, sub_eq_zero] using e2⟩

/-- The **five-phase arm data** of Definition 10.2.1 (a five-phase cap with parameters `(φ, ψ)`),
read through the arm equations (10.1) (`f' = (g + c f)/s − ρ_α`, `g' = ρ_β − (f + c g)/s`,
Lemmas 7.1.1 and 7.1.4) and the printed density table, in the range `0 < θ ≤ π/2` of
Chapter 10 and for cuts `0 < φ < ψ < θ/2`: both arms continuous on `[0, θ]`, no end edges
(`f(0) = g(θ) = 1/s`), and in the interior of each of the five phases the arms are
differentiable with the derivatives given by the table (`F = (f − τ)/s`, `G = (g − τ)/s`):

  phase | I `(0, φ)` | II `(φ, ψ)` | III `(ψ, θ − ψ)` | IV `(θ − ψ, θ − φ)` | V `(θ − φ, θ)`
  `ρ_α` | `0`        | `G`         | `G`              | `(1 + G)/2`          | `1/2`
  `ρ_β` | `1/2`      | `(1 + F)/2` | `F`              | `F`                  | `0`

(the arms are then piecewise `C¹`). No symmetry between `f` and `g` is assumed. -/
structure FiveArms (θ φ ψ : ℝ) (f g : ℝ → ℝ) : Prop where
  h0 : 0 < θ
  h1 : θ ≤ π / 2
  hφ : 0 < φ
  hφψ : φ < ψ
  hψ : ψ < θ / 2
  cf : ContinuousOn f (Icc 0 θ)
  cg : ContinuousOn g (Icc 0 θ)
  f0 : f 0 = 1 / sin θ
  gθ : g θ = 1 / sin θ
  dI : ∀ t ∈ Ioo 0 φ, HasDerivAt f ((g t + cos θ * f t) / sin θ - 0) t ∧
    HasDerivAt g (1 / 2 - (f t + cos θ * g t) / sin θ) t
  dII : ∀ t ∈ Ioo φ ψ,
    HasDerivAt f ((g t + cos θ * f t) / sin θ - (g t - tan (θ / 2)) / sin θ) t ∧
    HasDerivAt g ((1 + (f t - tan (θ / 2)) / sin θ) / 2 - (f t + cos θ * g t) / sin θ) t
  dIII : ∀ t ∈ Ioo ψ (θ - ψ),
    HasDerivAt f ((g t + cos θ * f t) / sin θ - (g t - tan (θ / 2)) / sin θ) t ∧
    HasDerivAt g ((f t - tan (θ / 2)) / sin θ - (f t + cos θ * g t) / sin θ) t
  dIV : ∀ t ∈ Ioo (θ - ψ) (θ - φ),
    HasDerivAt f ((g t + cos θ * f t) / sin θ - (1 + (g t - tan (θ / 2)) / sin θ) / 2) t ∧
    HasDerivAt g ((f t - tan (θ / 2)) / sin θ - (f t + cos θ * g t) / sin θ) t
  dV : ∀ t ∈ Ioo (θ - φ) θ, HasDerivAt f ((g t + cos θ * f t) / sin θ - 1 / 2) t ∧
    HasDerivAt g (0 - (f t + cos θ * g t) / sin θ) t

/-- The phase-I constant `λ = (g(0) + c/s)/s` of a pair of arms. -/
def lam1 (θ : ℝ) (g : ℝ → ℝ) : ℝ := (g 0 + cos θ / sin θ) / sin θ

/-- The defect `h(t) = f(t) − g(θ − t)` from the reflected pair. -/
def p1022Defect (θ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := f t - g (θ - t)

namespace FiveArms

variable {θ φ ψ : ℝ} {f g : ℝ → ℝ} (A : FiveArms θ φ ψ f g)
include A

set_option linter.unusedSectionVars false

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi A.h0 (by linarith [A.h1, pi_pos])
theorem hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [A.h0, pi_pos], A.h1⟩
theorem hk : 0 ≤ cos θ / sin θ := div_nonneg A.hc A.hs.le
theorem φθψ : φ < θ - ψ := by linarith [A.hφψ, A.hψ]
theorem θψχ : θ - ψ < θ - φ := by linarith [A.hφψ]
theorem χθ : θ - φ < θ := by linarith [A.hφ]
theorem ψθψ : ψ < θ - ψ := by linarith [A.hψ]

theorem contRefl {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 θ)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ θ) : ContinuousOn (fun t => u (θ - t)) (Icc a b) :=
  hu.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem cont {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 θ)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ θ) : ContinuousOn u (Icc a b) :=
  hu.mono fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩

theorem phaseI : ∀ t ∈ Icc 0 φ, f t = fI θ (lam1 θ g) t ∧ g t = gI θ (lam1 θ g) t :=
  p1022_phaseI A.hs.ne' (A.cont A.cf le_rfl (by linarith [A.hφψ, A.hψ, A.h0]))
    (A.cont A.cg le_rfl (by linarith [A.hφψ, A.hψ, A.h0]))
    (fun t ht => by simpa using (A.dI t ht).1) (fun t ht => (A.dI t ht).2) A.f0

/-- Phase V, by the mirror of phase I: `g(θ − t) = fI λ' t`, `f(θ − t) = gI λ' t` on `[0, φ]`. -/
theorem phaseV : ∀ t ∈ Icc 0 φ, g (θ - t) = fI θ (lam1 θ (fun t => f (θ - t))) t ∧
    f (θ - t) = gI θ (lam1 θ (fun t => f (θ - t))) t := by
  have hφθ : φ ≤ θ := by linarith [A.hφψ, A.hψ, A.h0]
  refine p1022_phaseI (f := fun t => g (θ - t)) (g := fun t => f (θ - t)) A.hs.ne'
    (A.contRefl A.cg le_rfl hφθ) (A.contRefl A.cf le_rfl hφθ) (fun t ht => ?_) (fun t ht => ?_)
    (by simpa using A.gθ)
  · have hm : θ - t ∈ Ioo (θ - φ) θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := ((A.dV (θ - t) hm).2).comp_const_sub θ t
    refine this.congr_deriv ?_
    ring
  · have hm : θ - t ∈ Ioo (θ - φ) θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := ((A.dV (θ - t) hm).1).comp_const_sub θ t
    refine this.congr_deriv ?_
    ring

theorem contDefect : ContinuousOn (p1022Defect θ f g) (Icc 0 θ) :=
  A.cf.sub (A.contRefl A.cg le_rfl le_rfl)

/-- On phases II–III the defect solves `h' = k h`. -/
theorem hasDerivAt_defect_mid {t : ℝ} (ht : t ∈ Ioo φ ψ ∪ Ioo ψ (θ - ψ)) :
    HasDerivAt (p1022Defect θ f g) (cos θ / sin θ * p1022Defect θ f g t) t := by
  have hs := A.hs.ne'
  rcases ht with ht | ht
  · have h1 := (A.dII t ht).1
    have h2 := ((A.dIV (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2).comp_const_sub θ t
    refine (h1.sub h2).congr_deriv ?_
    simp only [p1022Defect]; field_simp; ring
  · have h1 := (A.dIII t ht).1
    have h2 := ((A.dIII (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2).comp_const_sub θ t
    refine (h1.sub h2).congr_deriv ?_
    simp only [p1022Defect]; field_simp; ring

/-- On phase IV the defect solves `h'(t) = k h(t) − h(θ − t)/(2s)`. -/
theorem hasDerivAt_defect_IV {t : ℝ} (ht : t ∈ Ioo (θ - ψ) (θ - φ)) :
    HasDerivAt (p1022Defect θ f g)
      (cos θ / sin θ * p1022Defect θ f g t - p1022Defect θ f g (θ - t) / (2 * sin θ)) t := by
  have hs := A.hs.ne'
  have h1 := (A.dIV t ht).1
  have h2 := ((A.dII (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2).comp_const_sub θ t
  refine (h1.sub h2).congr_deriv ?_
  simp only [p1022Defect, sub_sub_cancel]; field_simp; ring

theorem defect_I {t : ℝ} (ht : t ∈ Icc 0 φ) :
    p1022Defect θ f g t = (lam1 θ g - lam1 θ (fun t => f (θ - t))) * sin t := by
  rw [p1022Defect, (A.phaseI t ht).1, (A.phaseV t ht).1, fI, fI]; ring

theorem defect_V {t : ℝ} (ht : t ∈ Icc (θ - φ) θ) :
    p1022Defect θ f g t = -((lam1 θ g - lam1 θ (fun t => f (θ - t))) * sin t) := by
  have hu : θ - t ∈ Icc 0 φ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e1 := (A.phaseV (θ - t) hu).2
  have e2 := (A.phaseI (θ - t) hu).2
  rw [sub_sub_cancel] at e1
  rw [p1022Defect, e1, e2, gI, gI, sub_sub_cancel]; ring

/-- `ψ − φ < 2 sin θ` (Jordan's inequality), the bound `(ψ − φ)/(2s) < 1` of the printed
proof. -/
theorem jordan : ψ - φ < 2 * sin θ := by
  have h1 := mul_le_sin A.h0.le A.h1
  have h2 : θ / 2 < 4 / π * θ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]; nlinarith [pi_lt_four, A.h0]
  have h3 : 4 / π * θ = 2 * (2 / π * θ) := by ring
  linarith [A.hφ, A.hψ]

/-- **The forced symmetry** (Proposition 10.2.2): the defect from the reflected pair vanishes. -/
theorem defect_eq_zero : ∀ t ∈ Icc 0 θ, p1022Defect θ f g t = 0 :=
  p1022_defect_zero (k := cos θ / sin θ) (s := sin θ)
    (b := lam1 θ g - lam1 θ (fun t => f (θ - t))) A.hk A.hs A.hφ A.hφψ A.hψ
    (by linarith [A.h1, pi_pos]) A.jordan A.contDefect (fun t ht => A.defect_I ht)
    (fun t ht => A.defect_V ht) (fun t ht => A.hasDerivAt_defect_mid ht)
    (fun t ht => A.hasDerivAt_defect_IV ht)

/-- **Proposition 10.2.2, symmetry**: `g(t) = f(θ − t)` on `[0, θ]`. -/
theorem symm : ∀ t ∈ Icc 0 θ, g t = f (θ - t) := by
  intro t ht
  have := A.defect_eq_zero (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [p1022Defect, sub_sub_cancel, sub_eq_zero] at this
  exact this.symm

end FiveArms

/-! ### The phases are given by the formulas -/

namespace FiveArms

variable {θ φ ψ : ℝ} {f g : ℝ → ℝ} (A : FiveArms θ φ ψ f g)
include A

set_option linter.unusedSectionVars false

/-- Phases II–III: `f = fMid` (the solution of `f' = k f + τ/s` continuing phase I at `φ`). -/
theorem f_mid : ∀ t ∈ Icc φ (θ - ψ), f t = fMid θ φ (lam1 θ g) t := by
  have hs := A.hs.ne'
  have hφ0 : (0 : ℝ) ≤ φ := A.hφ.le
  have hdu : ∀ t ∈ Ioo φ ψ ∪ Ioo ψ (θ - ψ),
      HasDerivAt f (cos θ / sin θ * f t + tan (θ / 2) / sin θ) t := by
    intro t ht
    rcases ht with ht | ht
    · exact (A.dII t ht).1.congr_deriv (arm_ode_mid θ _ _)
    · exact (A.dIII t ht).1.congr_deriv (arm_ode_mid θ _ _)
  have hdv : ∀ t, HasDerivAt (fMid θ φ (lam1 θ g))
      (cos θ / sin θ * fMid θ φ (lam1 θ g) t + tan (θ / 2) / sin θ) t :=
    fun t => hasDerivAt_fMid θ φ (lam1 θ g) t
  have hcv : ∀ a b : ℝ, ContinuousOn (fMid θ φ (lam1 θ g)) (Icc a b) :=
    fun a b => (continuous_fMid θ φ _).continuousOn
  have e1 := p1022_lin_unique (r := fun _ => tan (θ / 2) / sin θ) (a := φ) (b := ψ)
    (A.cont A.cf hφ0 (by linarith [A.ψθψ, A.χθ, A.θψχ])) (hcv _ _)
    (fun t ht => hdu t (Or.inl ht)) (fun t _ => hdv t)
    (by rw [fMid_self, (A.phaseI φ ⟨hφ0, le_rfl⟩).1])
  have e2 := p1022_lin_unique (r := fun _ => tan (θ / 2) / sin θ) (a := ψ) (b := θ - ψ)
    (A.cont A.cf (by linarith [A.hφψ, A.hφ]) (by linarith [A.hφ, A.hφψ])) (hcv _ _)
    (fun t ht => hdu t (Or.inr ht)) (fun t _ => hdv t) (e1 ψ ⟨A.hφψ.le, le_rfl⟩)
  intro t ht
  rcases le_total t ψ with h | h
  · exact e1 t ⟨ht.1, h⟩
  · exact e2 t ⟨h, ht.2⟩

/-- Phase IV: `f = fIV` (variation of constants, with the reflected forcing). -/
theorem f_IV : ∀ t ∈ Icc (θ - ψ) (θ - φ), f t = fIV θ φ ψ (lam1 θ g) t := by
  have hs := A.hs.ne'
  refine p1022_lin_unique (k := cos θ / sin θ)
    (r := fun x => (fMid θ φ (lam1 θ g) (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)
    (A.cont A.cf (by linarith [A.φθψ, A.hφ]) A.χθ.le)
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_fIV θ φ ψ _ t).continuousAt).continuousOn (fun t ht => ?_)
    (fun t _ => hasDerivAt_fIV θ φ ψ _ t) ?_
  · have hg : g t = fMid θ φ (lam1 θ g) (θ - t) := by
      rw [A.symm t ⟨by linarith [ht.1, A.φθψ, A.hφ], by linarith [ht.2, A.χθ]⟩]
      exact A.f_mid (θ - t) ⟨by linarith [ht.2], by linarith [ht.1, A.ψθψ]⟩
    refine (A.dIV t ht).1.congr_deriv ?_
    rw [arm_ode_IV, hg]
  · rw [fIV_self]
    exact A.f_mid (θ - ψ) ⟨A.φθψ.le, le_rfl⟩

/-- `λ` read from the two ends agrees (by the symmetry). -/
theorem lam1_refl : lam1 θ (fun t => f (θ - t)) = lam1 θ g := by
  simp only [lam1, sub_zero]
  rw [A.symm 0 ⟨le_rfl, A.h0.le⟩, sub_zero]

/-- Phase V: `f(t) = gI(θ − t)`, the mirror of phase I. -/
theorem f_V : ∀ t ∈ Icc (θ - φ) θ, f t = gI θ (lam1 θ g) (θ - t) := by
  intro t ht
  have := (A.phaseV (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
  rwa [sub_sub_cancel, A.lam1_refl] at this

/-- Continuity of `f` at `θ − φ`: the junction equation fixing `λ`. -/
theorem junction : fIV θ φ ψ (lam1 θ g) (θ - φ) = gI θ (lam1 θ g) φ := by
  rw [← A.f_IV (θ - φ) ⟨A.θψχ.le, le_rfl⟩, A.f_V (θ - φ) ⟨le_rfl, A.χθ.le⟩, sub_sub_cancel]

/-- `f` is the repository's five-phase arm `fivePhaseArm θ φ ψ λ` on `[0, θ]`. -/
theorem eq_arm : ∀ t ∈ Icc 0 θ, f t = fivePhaseArm θ φ ψ (lam1 θ g) t := by
  intro t ht
  rcases le_or_gt t φ with h1 | h1
  · rw [fivePhaseArm_of_le h1]; exact (A.phaseI t ⟨ht.1, h1⟩).1
  rcases le_or_gt t (θ - ψ) with h2 | h2
  · rw [fivePhaseArm_of_mid h1 h2]; exact A.f_mid t ⟨h1.le, h2⟩
  rcases le_or_gt t (θ - φ) with h3 | h3
  · rw [fivePhaseArm_of_IV h1 h2 h3]; exact A.f_IV t ⟨h2.le, h3⟩
  · rw [fivePhaseArm_of_gt h1 h2 h3]; exact A.f_V t ⟨h3.le, ht.2⟩

/-- `λ` is the constant `lamOf θ φ ψ` fixed by the continuity equation. -/
theorem lam1_eq : lam1 θ g = lamOf θ φ ψ :=
  (junction_iff A.h0 A.h1 A.hφ A.hφψ A.hψ).1 A.junction

end FiveArms

/-! ### The printed formulas with `E_k`, `f_m`, `κ` and `δ` -/

/-- `E_k(t) = ∫_0^t e^{k x} dx` (`= t ex(kt)`, and `= t` for `k = 0`). -/
def p1022E (k t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, exp (k * x)

/-- `f_m(t) = 1/s + E_k(t)/s² + κ e^{k t}`, `k = cot θ`. -/
def p1022Fm (θ κ t : ℝ) : ℝ :=
  1 / sin θ + p1022E (cos θ / sin θ) t / sin θ ^ 2 + κ * exp (cos θ / sin θ * t)

/-- `F_m = (f_m − τ)/s`. -/
def p1022FmF (θ κ t : ℝ) : ℝ := (p1022Fm θ κ t - tan (θ / 2)) / sin θ

/-- `δ(z) = (1/2) ∫_0^z e^{k(z − x)} (F_m(ψ − x) − 1) dx` (10.2). -/
def p1022Delta (θ ψ κ z : ℝ) : ℝ :=
  1 / 2 * ∫ x in (0 : ℝ)..z, exp (cos θ / sin θ * (z - x)) * (p1022FmF θ κ (ψ - x) - 1)

theorem hasDerivAt_p1022E (k t : ℝ) : HasDerivAt (p1022E k) (exp (k * t)) t :=
  ((by fun_prop : Continuous fun x => exp (k * x)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `k E_k(t) = e^{k t} − 1`. -/
theorem mul_p1022E (k t : ℝ) : k * p1022E k t = exp (k * t) - 1 := by
  have hd : ∀ x, HasDerivAt (fun t => k * p1022E k t - exp (k * t)) 0 x := fun x => by
    have h2 : HasDerivAt (fun t => exp (k * t)) (exp (k * x) * k) x := by
      simpa using ((hasDerivAt_id x).const_mul k).exp
    exact (((hasDerivAt_p1022E k x).const_mul k).sub h2).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simp only [p1022E, intervalIntegral.integral_same, mul_zero, exp_zero] at this
  simp only [p1022E]
  linarith

/-- `f_m` solves the phase II–III equation `f' = k f + τ/s`. -/
theorem hasDerivAt_p1022Fm {θ : ℝ} (hs : sin θ ≠ 0) (κ t : ℝ) :
    HasDerivAt (p1022Fm θ κ) (cos θ / sin θ * p1022Fm θ κ t + tan (θ / 2) / sin θ) t := by
  have h2 : HasDerivAt (fun t => exp (cos θ / sin θ * t))
      (exp (cos θ / sin θ * t) * (cos θ / sin θ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  refine ((((hasDerivAt_p1022E _ t).div_const (sin θ ^ 2)).const_add (1 / sin θ)).add
    (h2.const_mul κ)).congr_deriv ?_
  have hE := mul_p1022E (cos θ / sin θ) t
  rw [p1022Fm, tan_half_eq hs]
  linear_combination (-1 / sin θ ^ 2) * hE

theorem continuous_p1022Fm {θ : ℝ} (hs : sin θ ≠ 0) (κ : ℝ) : Continuous (p1022Fm θ κ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_p1022Fm hs κ t).continuousAt

/-- `δ` is the variation-of-constants solution of `δ' = k δ + (F_m(ψ − z) − 1)/2`, `δ(0) = 0`. -/
theorem p1022Delta_eq_linODE (θ ψ κ : ℝ) :
    p1022Delta θ ψ κ =
      linODE (cos θ / sin θ) (fun x => 1 / 2 * (p1022FmF θ κ (ψ - x) - 1)) 0 0 := by
  funext z
  rw [p1022Delta, linODE, mul_zero, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

theorem hasDerivAt_p1022Delta {θ : ℝ} (hs : sin θ ≠ 0) (ψ κ z : ℝ) :
    HasDerivAt (p1022Delta θ ψ κ)
      (cos θ / sin θ * p1022Delta θ ψ κ z + 1 / 2 * (p1022FmF θ κ (ψ - z) - 1)) z := by
  rw [p1022Delta_eq_linODE]
  have hc : Continuous fun x => 1 / 2 * (p1022FmF θ κ (ψ - x) - 1) := by
    have := continuous_p1022Fm hs κ
    unfold p1022FmF; fun_prop
  exact hasDerivAt_linODE _ hc _ _ _

/-- The constant `κ` of Proposition 10.2.2: the phase II–III solution through `(φ, f(φ))`,
extended back to time zero, has value `1/s + κ` there. -/
def p1022Kappa (θ φ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f φ - 1 / sin θ - p1022E (cos θ / sin θ) φ / sin θ ^ 2) * exp (-(cos θ / sin θ * φ))

theorem p1022Fm_p1022Kappa (θ φ : ℝ) (f : ℝ → ℝ) : p1022Fm θ (p1022Kappa θ φ f) φ = f φ := by
  have e : exp (-(cos θ / sin θ * φ)) * exp (cos θ / sin θ * φ) = 1 := by
    rw [← exp_add]; simp
  simp only [p1022Fm, p1022Kappa]
  rw [mul_assoc, e]; ring

theorem p1022Fm_zero (θ κ : ℝ) : p1022Fm θ κ 0 = 1 / sin θ + κ := by
  simp [p1022Fm, p1022E]

/-- `g_I = s f_I' − c f_I`. -/
theorem gI_eq_deriv_fI {θ : ℝ} (hs : sin θ ≠ 0) (lam x : ℝ) :
    gI θ lam x = sin θ * deriv (fI θ lam) x - cos θ * fI θ lam x := by
  rw [(hasDerivAt_fI θ lam x).deriv, gI, fI, sin_sub]
  field_simp
  ring

namespace FiveArms

variable {θ φ ψ : ℝ} {f g : ℝ → ℝ} (A : FiveArms θ φ ψ f g)
include A

set_option linter.unusedSectionVars false

/-- On `t ≥ φ`, `fMid = f_m` with `κ = (p1022Kappa θ φ f)`. -/
theorem fMid_eq_p1022Fm {t : ℝ} (ht : φ ≤ t) :
    fMid θ φ (lam1 θ g) t = p1022Fm θ (p1022Kappa θ φ f) t := by
  have hs := A.hs.ne'
  refine p1022_lin_unique (k := cos θ / sin θ) (r := fun _ => tan (θ / 2) / sin θ)
    (continuous_fMid θ φ _).continuousOn (continuous_p1022Fm hs _).continuousOn
    (fun x _ => hasDerivAt_fMid θ φ _ x) (fun x _ => hasDerivAt_p1022Fm hs _ x) ?_ t ⟨ht, le_rfl⟩
  rw [fMid_self, p1022Fm_p1022Kappa θ φ f, (A.phaseI φ ⟨A.hφ.le, le_rfl⟩).1]

/-- Phases II–III: `f = f_m`. -/
theorem f_mid_p1022Fm : ∀ t ∈ Icc φ (θ - ψ), f t = p1022Fm θ (p1022Kappa θ φ f) t := fun t ht =>
  (A.f_mid t ht).trans (A.fMid_eq_p1022Fm ht.1)

/-- Phase IV: `f(t) = f_m(t) + δ(t − θ + ψ)`. -/
theorem f_IV_p1022Fm : ∀ t ∈ Icc (θ - ψ) (θ - φ),
    f t = p1022Fm θ (p1022Kappa θ φ f) t + p1022Delta θ ψ (p1022Kappa θ φ f) (t - θ + ψ) := by
  have hs := A.hs.ne'
  have hD : ∀ t ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt
      (fun t => p1022Fm θ (p1022Kappa θ φ f) t + p1022Delta θ ψ (p1022Kappa θ φ f) (t - θ + ψ))
      (cos θ / sin θ * (p1022Fm θ (p1022Kappa θ φ f) t +
          p1022Delta θ ψ (p1022Kappa θ φ f) (t - θ + ψ)) +
        ((fMid θ φ (lam1 θ g) (θ - t) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)) t := by
    intro t ht
    have h1 := hasDerivAt_p1022Fm hs (p1022Kappa θ φ f) t
    have h2 := (hasDerivAt_p1022Delta hs ψ (p1022Kappa θ φ f) (t - θ + ψ)).comp t
      (((hasDerivAt_id t).sub_const θ).add_const ψ)
    refine (h1.add h2).congr_deriv ?_
    rw [A.fMid_eq_p1022Fm (by linarith [ht.2] : φ ≤ θ - t), p1022FmF,
      show ψ - (t - θ + ψ) = θ - t by ring]
    field_simp
    ring
  have hcD : ContinuousOn
      (fun t => p1022Fm θ (p1022Kappa θ φ f) t + p1022Delta θ ψ (p1022Kappa θ φ f) (t - θ + ψ))
      (Icc (θ - ψ) (θ - φ)) := by
    have h1 := continuous_p1022Fm hs (p1022Kappa θ φ f)
    have h2 : Continuous (p1022Delta θ ψ (p1022Kappa θ φ f)) :=
      continuous_iff_continuousAt.mpr fun z =>
        (hasDerivAt_p1022Delta hs ψ (p1022Kappa θ φ f) z).continuousAt
    fun_prop
  intro t ht
  rw [A.f_IV t ht]
  refine p1022_lin_unique (k := cos θ / sin θ)
    (r := fun x => (fMid θ φ (lam1 θ g) (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_fIV θ φ ψ _ t).continuousAt).continuousOn hcD
    (fun t _ => hasDerivAt_fIV θ φ ψ _ t) hD ?_ t ht
  rw [fIV_self, A.fMid_eq_p1022Fm A.φθψ.le, show θ - ψ - θ + ψ = 0 by ring, p1022Delta]
  simp

end FiveArms

/-! ### Existence: the formulas define a five-phase cap -/

theorem p1022_rhoA_I {θ φ ψ lam t : ℝ} (h : t ≤ φ) : rhoA θ φ ψ lam t = 0 := by
  rw [rhoA, if_pos h]

theorem p1022_rhoA_mid {θ φ ψ lam t : ℝ} (h1 : φ < t) (h2 : t ≤ θ - ψ) :
    rhoA θ φ ψ lam t = Ga θ (fivePhaseArm θ φ ψ lam) t := by
  rw [rhoA, if_neg (not_le.2 h1), if_pos h2]

theorem p1022_rhoA_IV {θ φ ψ lam t : ℝ} (h1 : φ < t) (h2 : θ - ψ < t) (h3 : t ≤ θ - φ) :
    rhoA θ φ ψ lam t = (1 + Ga θ (fivePhaseArm θ φ ψ lam) t) / 2 := by
  rw [rhoA, if_neg (not_le.2 h1), if_neg (not_le.2 h2), if_pos h3]

theorem p1022_rhoA_V {θ φ ψ lam t : ℝ} (h1 : φ < t) (h2 : θ - ψ < t) (h3 : θ - φ < t) :
    rhoA θ φ ψ lam t = 1 / 2 := by
  rw [rhoA, if_neg (not_le.2 h1), if_neg (not_le.2 h2), if_neg (not_le.2 h3)]

/-- **Proposition 10.2.2, existence**: for `0 < θ ≤ π/2`, cuts `0 < φ < ψ < θ/2`, and a constant
`λ` making the arm continuous at `θ − φ`, the formulas define a five-phase cap: the arms
`f = fivePhaseArm θ φ ψ λ` and `g(t) = f(θ − t)` satisfy all of Definition 10.2.1. -/
theorem fiveArms_of_junction {θ φ ψ lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    FiveArms θ φ ψ (fivePhaseArm θ φ ψ lam) (fun t => fivePhaseArm θ φ ψ lam (θ - t)) := by
  have S := RA.Setup.NoMatch.of_junction hθ0 hθ1 hφ hφψ hψ hJ
  have hc := S.continuous_arm
  set F := fivePhaseArm θ φ ψ lam with hF
  have nb : ∀ {t : ℝ}, t ≠ φ → t ≠ θ - ψ → t ≠ θ - φ → t ∉ breaks θ φ ψ := by
    intro t h1 h2 h3
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨h1, h2, h3⟩
  have df : ∀ {t : ℝ}, t ≠ φ → t ≠ θ - ψ → t ≠ θ - φ →
      HasDerivAt F ((F (θ - t) + cos θ * F t) / sin θ - rhoA θ φ ψ lam t) t :=
    fun h1 h2 h3 => S.hasDerivAt_arm (nb h1 h2 h3)
  have dg : ∀ {t : ℝ}, θ - t ≠ φ → θ - t ≠ θ - ψ → θ - t ≠ θ - φ →
      HasDerivAt (fun t => F (θ - t))
        (rhoA θ φ ψ lam (θ - t) - (F t + cos θ * F (θ - t)) / sin θ) t := by
    intro t h1 h2 h3
    refine ((S.hasDerivAt_arm (nb h1 h2 h3)).comp_const_sub θ t).congr_deriv ?_
    simp only [sub_sub_cancel]
    ring
  have hτ : ∀ x, Ga θ F (θ - x) = (F x - tan (θ / 2)) / sin θ := fun x => by
    rw [Ga, sub_sub_cancel]
  refine ⟨hθ0, hθ1, hφ, hφψ, hψ, hc.continuousOn, (hc.comp (by fun_prop)).continuousOn,
    by rw [hF, fivePhaseArm_zero hφ.le], by simp only [sub_self]; rw [hF, fivePhaseArm_zero hφ.le],
    fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
    fun t ht => ⟨?_, ?_⟩⟩
  -- phase I
  · refine (df (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_I ht.2.le]
  · refine (dg (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_V (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])]
  -- phase II
  · refine (df (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_mid ht.1 (by linarith [ht.1, ht.2]), Ga]
  · refine (dg (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_IV (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2]), hτ]
  -- phase III
  · refine (df (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_mid (by linarith [ht.1, ht.2]) ht.2.le, Ga]
  · refine (dg (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_mid (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]), hτ]
  -- phase IV
  · refine (df (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_IV (by linarith [ht.1, ht.2]) ht.1 ht.2.le, Ga]
  · refine (dg (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_mid (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]), hτ]
  -- phase V
  · refine (df (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_V (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) ht.1]
  · refine (dg (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2])).congr_deriv ?_
    rw [p1022_rhoA_I (by linarith [ht.1, ht.2])]

/-! ### Proposition 10.2.2 -/

/-- **Proposition 10.2.2 (Arm propagation)**, in the range `0 < θ ≤ π/2` of Chapter 10
(`θ = π/2`, i.e. `k = 0`, included). Every five-phase cap (`FiveArms`, Definition 10.2.1 read
through the arm equations (10.1)) satisfies `g(t) = f(θ − t)`, and with `λ` the phase-I constant
and `κ` defined by extending the phase II–III equation back to time zero (value `1/s + κ` there):
* I: `f(t) = (1 + cos t)/(2s) + λ sin t` and `g = s f_I' − c f_I`;
* II–III: `f = f_m`, `f_m(t) = 1/s + E_k(t)/s² + κ e^{kt}` (`p1022Fm`, `E_k = p1022E`);
* IV: `f(t) = f_m(t) + δ(t − θ + ψ)` with `δ` of (10.2) (`p1022Delta`);
* V: `f(t) = s f_I'(θ − t) − c f_I(θ − t)`;
* continuity at `φ` and at `θ − φ` gives the two linear equations
  `f_m(φ) = f_I(φ)` and `f_m(θ − φ) + δ(ψ − φ) = g_I(φ)` for `κ, λ`.
Moreover `λ = lamOf θ φ ψ` and `f` is the repository's arm `fivePhaseArm θ φ ψ λ` on `[0, θ]`. -/
theorem prop1022 {θ φ ψ : ℝ} {f g : ℝ → ℝ} (A : FiveArms θ φ ψ f g) :
    (∀ t ∈ Icc 0 θ, g t = f (θ - t)) ∧
    ∃ lam κ : ℝ, p1022Fm θ κ 0 = 1 / sin θ + κ ∧
      (∀ t ∈ Icc 0 φ, f t = (1 + cos t) / (2 * sin θ) + lam * sin t ∧
        g t = sin θ * deriv (fI θ lam) t - cos θ * fI θ lam t) ∧
      (∀ t ∈ Icc φ (θ - ψ), f t = p1022Fm θ κ t) ∧
      (∀ t ∈ Icc (θ - ψ) (θ - φ), f t = p1022Fm θ κ t + p1022Delta θ ψ κ (t - θ + ψ)) ∧
      (∀ t ∈ Icc (θ - φ) θ, f t = sin θ * deriv (fI θ lam) (θ - t) - cos θ * fI θ lam (θ - t)) ∧
      p1022Fm θ κ φ = fI θ lam φ ∧
      p1022Fm θ κ (θ - φ) + p1022Delta θ ψ κ (ψ - φ) = gI θ lam φ ∧
      lam = lamOf θ φ ψ ∧
      (∀ t ∈ Icc 0 θ, f t = fivePhaseArm θ φ ψ lam t) := by
  have hs := A.hs.ne'
  have hIV := A.f_IV_p1022Fm (θ - φ) ⟨A.θψχ.le, le_rfl⟩
  rw [show θ - φ - θ + ψ = ψ - φ by ring] at hIV
  refine ⟨A.symm, lam1 θ g, p1022Kappa θ φ f, p1022Fm_zero _ _, fun t ht => ?_, A.f_mid_p1022Fm,
    A.f_IV_p1022Fm, fun t ht => ?_, ?_, ?_, A.lam1_eq, A.eq_arm⟩
  · obtain ⟨h1, h2⟩ := A.phaseI t ht
    exact ⟨h1, h2.trans (gI_eq_deriv_fI hs _ _)⟩
  · rw [← gI_eq_deriv_fI hs]; exact A.f_V t ht
  · rw [p1022Fm_p1022Kappa]; exact (A.phaseI φ ⟨A.hφ.le, le_rfl⟩).1
  · rw [← hIV, A.f_V (θ - φ) ⟨le_rfl, A.χθ.le⟩, sub_sub_cancel]

/-- **Proposition 10.2.2, existence and uniqueness of the five-phase cap with prescribed cuts**
(`0 < θ ≤ π/2`, `0 < φ < ψ < θ/2`): the arms `f = fivePhaseArm θ φ ψ (lamOf θ φ ψ)`,
`g(t) = f(θ − t)` form a five-phase cap, and every five-phase cap with these cuts has these arms
on `[0, θ]`. -/
theorem prop1022_existsUnique {θ φ ψ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    FiveArms θ φ ψ (fivePhaseArm θ φ ψ (lamOf θ φ ψ))
      (fun t => fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - t)) ∧
    ∀ f g : ℝ → ℝ, FiveArms θ φ ψ f g → ∀ t ∈ Icc 0 θ,
      f t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) t ∧
      g t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - t) := by
  refine ⟨fiveArms_of_junction hθ0 hθ1 hφ hφψ hψ ((junction_iff hθ0 hθ1 hφ hφψ hψ).2 rfl),
    fun f g A t ht => ?_⟩
  have e := A.eq_arm
  rw [A.lam1_eq] at e
  exact ⟨e t ht, (A.symm t ht).trans (e (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩

end AngledSofa.Paper
