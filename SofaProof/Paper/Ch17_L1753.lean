import SofaProof.Obtuse.PatternII.Concavity

/-!
# Lemma 17.5.3 (Quadratic part), as printed

**Lemma 17.5.3 (Quadratic part).** For `L = (a, b) ∈ H₀`, with `y, f, g` computed from `L` and
`λ = y₁(γ) − y₁(0) = (b(γ) − a(0))/s`,
`Q₂(L) = 3 J(y) − ½ ∫₀^γ (f² + g²) dt − (s/(4|c|)) λ²`.

## Conventions (Section 17.5.1)

* `γ = π − θ`, `s = sin θ`, `c = cos θ`, `π/2 < θ < π`. The frame is
  `e₁(t) = (sin(θ + t), −cos(θ + t))`, `e₂(t) = (sin t, −cos t)`, `v₁(t) = (cos(θ + t), sin(θ + t))`,
  `v₂(t) = (cos t, sin t)` (Section 17.1, with `γ − t = π − (θ + t)`).
* `H = C²([0, γ])²` and `H₀ = {(a, b) ∈ H : a(γ) = b(0) = 0}`. Here `a, b : ℝ → ℝ` are
  `ContDiffOn ℝ 2` on `[0, γ]`, and their derivatives are the one-sided derivatives within
  `[0, γ]` (`derivWithin`, written `d1`, `d2`); only the values on `[0, γ]` matter.
* For `d = (a, b)`: the outer corner `y = (a v₂ − b v₁)/s`, the contacts `A = a e₁ + a′ v₁`,
  `C = b e₂ + b′ v₂`, the tip `V = ((a(0) + b(γ))/(2s), (b(γ) − a(0))/(2c))`, the arms
  `f = a′ + (b − c a)/s`, `g = (a − c b)/s − b′`.
* `J(p) = ½ ∫₀^γ p × p′ dt` for a curve, `J(P₁, P₂) = ½ P₁ × P₂` for a segment, with
  `P × Q = P₁ Q₂ − P₂ Q₁`.
* `Q(d)` is the signed area (17.13) of the closed curve
  `q → C(0) → C → V → A(0) → A → q(0)`, and its homogeneous quadratic part `Q₂` is obtained by
  replacing `w` by `0`, that is `q` by `y`:
  `Q₂(d) = J(y) + J(C) + J(A) + ½ [y(γ) × C(0) + C(γ) × V + V × A(0) + A(γ) × y(0)]` (`Q2`).

## Main results

* `lemma1753`: the identity of Lemma 17.5.3, and `λ = y₁(γ) − y₁(0) = (b(γ) − a(0))/s`.
* `Q2_eq_Psi`: `Q₂(L) = Ψ(y_L)` with `Ψ` = `Concavity.Psi` of (17.16) (Section 17.7), and
  `y_L ∈ 𝒴` (`y₂(0) = y₂(γ) = 0`).

## Proof

As in the printed proof via Lemma 17.5.2 and (8.7): on each contact arc, with `A = y + f v₁`
and `C = y − g v₂`, `A × A′ = y × y′ + (a f)′ − f²` and `C × C′ = y × y′ − (b g)′ − g²`. Their sum
is the pointwise identity `alg_core` (a polynomial identity in the frame, checked by computer
algebra; the cofactors are given to `linear_combination`). Integrating, `J(A) + J(C) =
2 J(y) − ½ ∫ (f² + g²) + ½ [a f − b g]₀^γ`. With `a(γ) = b(0) = 0`, the end terms and the four
joins add up to the tip contribution `s λ²/(4c) = −s λ²/(4|c|)` (`alg_boundary`).
-/

noncomputable section

namespace AngledSofa.Obtuse.L1753

open Real Set MeasureTheory intervalIntegral Filter Topology

/-! ## Definitions -/

/-- The derivative of `a` within `[0, γ]`, `γ = π − θ`. -/
def d1 (θ : ℝ) (a : ℝ → ℝ) : ℝ → ℝ := derivWithin a (Icc 0 (π - θ))

/-- The second derivative of `a` within `[0, γ]`. -/
def d2 (θ : ℝ) (a : ℝ → ℝ) : ℝ → ℝ := derivWithin (d1 θ a) (Icc 0 (π - θ))

/-- The cross product `P × Q = P₁ Q₂ − P₂ Q₁`. -/
def crs (p1 p2 q1 q2 : ℝ) : ℝ := p1 * q2 - p2 * q1

/-- `J(p) = ½ ∫₀^γ p × p′ dt` for a curve `p = (p₁, p₂)` on `[0, γ]`. -/
def J (γ : ℝ) (p1 p2 : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in (0 : ℝ)..γ, (p1 t * deriv p2 t - p2 t * deriv p1 t)

/-- The outer corner `y = (a v₂ − b v₁)/s`, first coordinate. -/
def y1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := (a t * cos t - b t * cos (θ + t)) / sin θ

/-- The outer corner `y = (a v₂ − b v₁)/s`, second coordinate. -/
def y2 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := (a t * sin t - b t * sin (θ + t)) / sin θ

/-- The contact `A = a e₁ + a′ v₁`, first coordinate. -/
def A1 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := a t * sin (θ + t) + d1 θ a t * cos (θ + t)

/-- The contact `A = a e₁ + a′ v₁`, second coordinate. -/
def A2 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := -(a t * cos (θ + t)) + d1 θ a t * sin (θ + t)

/-- The contact `C = b e₂ + b′ v₂`, first coordinate. -/
def C1 (θ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := b t * sin t + d1 θ b t * cos t

/-- The contact `C = b e₂ + b′ v₂`, second coordinate. -/
def C2 (θ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := -(b t * cos t) + d1 θ b t * sin t

/-- The tip `V`, the intersection of `{e₁(0) · z = a(0)}` and `{e₂(γ) · z = b(γ)}`, first
coordinate. -/
def V1 (θ : ℝ) (a b : ℝ → ℝ) : ℝ := (a 0 + b (π - θ)) / (2 * sin θ)

/-- The tip `V`, second coordinate. -/
def V2 (θ : ℝ) (a b : ℝ → ℝ) : ℝ := (b (π - θ) - a 0) / (2 * cos θ)

/-- The arm `f = e₁ · y′ = a′ + (b − c a)/s` of (17.2). -/
def fL (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := d1 θ a t + (b t - cos θ * a t) / sin θ

/-- The arm `g = −e₂ · y′ = (a − c b)/s − b′` of (17.2). -/
def gL (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := (a t - cos θ * b t) / sin θ - d1 θ b t

/-- `λ = (b(γ) − a(0))/s`. -/
def lam (θ : ℝ) (a b : ℝ → ℝ) : ℝ := (b (π - θ) - a 0) / sin θ

/-- **The quadratic part** `Q₂` of the signed area (17.13): `q` replaced by `y`,
`Q₂(d) = J(y) + J(C) + J(A) + ½ [y(γ) × C(0) + C(γ) × V + V × A(0) + A(γ) × y(0)]`. -/
def Q2 (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  J (π - θ) (y1 θ a b) (y2 θ a b) + J (π - θ) (C1 θ b) (C2 θ b) + J (π - θ) (A1 θ a) (A2 θ a) +
    (1 / 2) * (crs (y1 θ a b (π - θ)) (y2 θ a b (π - θ)) (C1 θ b 0) (C2 θ b 0) +
      crs (C1 θ b (π - θ)) (C2 θ b (π - θ)) (V1 θ a b) (V2 θ a b) +
      crs (V1 θ a b) (V2 θ a b) (A1 θ a 0) (A2 θ a 0) +
      crs (A1 θ a (π - θ)) (A2 θ a (π - θ)) (y1 θ a b 0) (y2 θ a b 0))

/-! ## Algebra -/

/-- The pointwise identity `A × A′ + C × C′ = 2 y × y′ − (f² + g²) + (a f − b g)′`. -/
theorem alg_core (s c st ct sT cT a a1 a2 b b1 b2 iv : ℝ) (hsT : sT = s * ct + c * st)
    (hcT : cT = c * ct - s * st) (hiv : s * iv = 1) (ht : st ^ 2 + ct ^ 2 = 1)
    (hs : s ^ 2 + c ^ 2 = 1) :
    crs (b * st + b1 * ct) (-(b * ct) + b1 * st) ((b + b2) * ct) ((b + b2) * st) +
        crs (a * sT + a1 * cT) (-(a * cT) + a1 * sT) ((a + a2) * cT) ((a + a2) * sT) =
      2 * crs ((a * ct - b * cT) * iv) ((a * st - b * sT) * iv)
          ((a1 * ct - a * st - (b1 * cT - b * sT)) * iv)
          ((a1 * st + a * ct - (b1 * sT + b * cT)) * iv) -
        ((a1 + (b - c * a) * iv) ^ 2 + ((a - c * b) * iv - b1) ^ 2) +
        (a1 * (a1 + (b - c * a) * iv) + a * (a2 + (b1 - c * a1) * iv) -
          b1 * ((a - c * b) * iv - b1) - b * ((a1 - c * b1) * iv - b2)) := by
  subst hsT hcT
  unfold crs
  linear_combination
    (-a ^ 2 * iv * s - a ^ 2 + 2 * a * b1 * ct ^ 2 * iv + 2 * a * b1 * iv * st ^ 2 -
      2 * a1 * b * ct ^ 2 * iv - 2 * a1 * b * iv * st ^ 2 - 2 * b ^ 2 * ct ^ 2 * iv * s -
      2 * b ^ 2 * ct ^ 2 - 2 * b ^ 2 * iv * s * st ^ 2 + b ^ 2 * iv * s - 2 * b ^ 2 * st ^ 2 +
      b ^ 2) * hiv +
    (a ^ 2 * c ^ 2 - 2 * a ^ 2 * iv ^ 2 + a ^ 2 * s ^ 2 + a * a2 * c ^ 2 + a * a2 * s ^ 2 +
      4 * a * b * c * iv ^ 2 + 2 * a * b1 * iv - 2 * a1 * b * iv - 2 * b ^ 2 * c ^ 2 * iv ^ 2 -
      b ^ 2 + b * b2) * ht +
    (a ^ 2 * iv ^ 2 + a ^ 2 + a * a2 - b ^ 2 * iv ^ 2) * hs

/-! ## Calculus on `[0, γ]` -/

/-- A function that is `C¹` on `[0, γ]` has derivative `derivWithin f [0, γ]` at interior points. -/
theorem hasDerivAt_of_contDiffOn {γ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 γ)) {t : ℝ}
    (ht : t ∈ Ioo 0 γ) : HasDerivAt f (derivWithin f (Icc 0 γ) t) t := by
  have hn : Icc 0 γ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd := ((hf.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).differentiableAt hn
  rw [derivWithin_of_mem_nhds hn]
  exact hd.hasDerivAt

/-- Interval integrals over `[0, γ]` agree if the integrands agree on `(0, γ)`. -/
theorem integral_congr_Ioo {γ : ℝ} (hγ : 0 ≤ γ) {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo 0 γ, f t = g t) :
    ∫ t in (0 : ℝ)..γ, f t = ∫ t in (0 : ℝ)..γ, g t := by
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume γ] with t htb ht
  rw [uIoc_of_le hγ] at ht
  exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- The regularity of `C²` data on `[0, γ]`. -/
structure Reg (θ : ℝ) (a : ℝ → ℝ) : Prop where
  c0 : ContinuousOn a (Icc 0 (π - θ))
  c1 : ContinuousOn (d1 θ a) (Icc 0 (π - θ))
  c2 : ContinuousOn (d2 θ a) (Icc 0 (π - θ))
  h1 : ∀ t ∈ Ioo 0 (π - θ), HasDerivAt a (d1 θ a t) t
  h2 : ∀ t ∈ Ioo 0 (π - θ), HasDerivAt (d1 θ a) (d2 θ a t) t

theorem reg_of_contDiffOn {θ : ℝ} (hγ : 0 < π - θ) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc 0 (π - θ))) : Reg θ a := by
  have hU : UniqueDiffOn ℝ (Icc 0 (π - θ)) := uniqueDiffOn_Icc hγ
  have ha1 : ContDiffOn ℝ 1 (d1 θ a) (Icc 0 (π - θ)) := ha.derivWithin hU (by norm_num)
  exact ⟨ha.continuousOn, ha1.continuousOn, ha1.continuousOn_derivWithin hU le_rfl,
    fun t ht => hasDerivAt_of_contDiffOn (ha.of_le (by norm_num)) ht,
    fun t ht => hasDerivAt_of_contDiffOn ha1 ht⟩

/-! ## Lemma 17.5.3 -/

variable {θ : ℝ}

/-- **Lemma 17.5.3 (Quadratic part)**, as printed. For `π/2 < θ < π` and `L = (a, b) ∈ H₀`
(`a, b` of class `C²` on `[0, γ]` with `a(γ) = b(0) = 0`), with `y, f, g` computed from `L`:
`λ = y₁(γ) − y₁(0) = (b(γ) − a(0))/s` and
`Q₂(L) = 3 J(y) − ½ ∫₀^γ (f² + g²) dt − (s/(4|c|)) λ²`. -/
theorem lemma1753 (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc 0 (π - θ))) (hb : ContDiffOn ℝ 2 b (Icc 0 (π - θ)))
    (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) :
    lam θ a b = y1 θ a b (π - θ) - y1 θ a b 0 ∧
    Q2 θ a b = 3 * J (π - θ) (y1 θ a b) (y2 θ a b) -
      (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (fL θ a b t ^ 2 + gL θ a b t ^ 2)) -
      sin θ / (4 * |cos θ|) * lam θ a b ^ 2 := by
  have hpi := pi_pos
  have hγ : 0 < π - θ := by linarith
  have hs0 : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hθγ : θ + (π - θ) = π := by ring
  constructor
  · simp only [lam, y1, hθγ, cos_pi, haγ, hb0, cos_zero, add_zero]
    field_simp
    ring
  set γ := π - θ with hγdef
  obtain ⟨ca0, ca1, ca2, da1, da2⟩ := reg_of_contDiffOn hγ ha
  obtain ⟨cb0, cb1, cb2, db1, db2⟩ := reg_of_contDiffOn hγ hb
  set a1 := d1 θ a with ha1
  set a2 := d2 θ a with ha2
  set b1 := d1 θ b with hb1
  set b2 := d2 θ b with hb2
  have hsT : ∀ t, HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := fun t => by
    have := ((hasDerivAt_id t).const_add θ).sin; simpa using this
  have hcT : ∀ t, HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := fun t => by
    have := ((hasDerivAt_id t).const_add θ).cos; simpa using this
  -- explicit derivatives on `(0, γ)`
  set Y1d : ℝ → ℝ := fun t =>
    (a1 t * cos t - a t * sin t - (b1 t * cos (θ + t) - b t * sin (θ + t))) / sin θ with hY1d
  set Y2d : ℝ → ℝ := fun t =>
    (a1 t * sin t + a t * cos t - (b1 t * sin (θ + t) + b t * cos (θ + t))) / sin θ with hY2d
  have dY1 : ∀ t ∈ Ioo 0 γ, HasDerivAt (y1 θ a b) (Y1d t) t := fun t ht => by
    have := (((da1 t ht).mul (hasDerivAt_cos t)).sub ((db1 t ht).mul (hcT t))).div_const (sin θ)
    exact this.congr_deriv (by simp only [hY1d]; ring)
  have dY2 : ∀ t ∈ Ioo 0 γ, HasDerivAt (y2 θ a b) (Y2d t) t := fun t ht => by
    have := (((da1 t ht).mul (hasDerivAt_sin t)).sub ((db1 t ht).mul (hsT t))).div_const (sin θ)
    exact this.congr_deriv (by simp only [hY2d])
  have dA1 : ∀ t ∈ Ioo 0 γ, HasDerivAt (A1 θ a) ((a t + a2 t) * cos (θ + t)) t := fun t ht => by
    have := ((da1 t ht).mul (hsT t)).add ((da2 t ht).mul (hcT t))
    exact this.congr_deriv (by ring)
  have dA2 : ∀ t ∈ Ioo 0 γ, HasDerivAt (A2 θ a) ((a t + a2 t) * sin (θ + t)) t := fun t ht => by
    have := (((da1 t ht).mul (hcT t)).neg).add ((da2 t ht).mul (hsT t))
    exact this.congr_deriv (by ring)
  have dC1 : ∀ t ∈ Ioo 0 γ, HasDerivAt (C1 θ b) ((b t + b2 t) * cos t) t := fun t ht => by
    have := ((db1 t ht).mul (hasDerivAt_sin t)).add ((db2 t ht).mul (hasDerivAt_cos t))
    exact this.congr_deriv (by ring)
  have dC2 : ∀ t ∈ Ioo 0 γ, HasDerivAt (C2 θ b) ((b t + b2 t) * sin t) t := fun t ht => by
    have := (((db1 t ht).mul (hasDerivAt_cos t)).neg).add ((db2 t ht).mul (hasDerivAt_sin t))
    exact this.congr_deriv (by ring)
  -- the potential `a f − b g`
  set H : ℝ → ℝ := fun t => a t * fL θ a b t - b t * gL θ a b t with hH
  set Hd : ℝ → ℝ := fun t => a1 t * fL θ a b t + a t * (a2 t + (b1 t - cos θ * a1 t) / sin θ) -
    b1 t * gL θ a b t - b t * ((a1 t - cos θ * b1 t) / sin θ - b2 t) with hHd
  have dH : ∀ t ∈ Ioo 0 γ, HasDerivAt H (Hd t) t := fun t ht => by
    have df : HasDerivAt (fL θ a b) (a2 t + (b1 t - cos θ * a1 t) / sin θ) t := by
      have := (da2 t ht).add (((db1 t ht).sub ((da1 t ht).const_mul (cos θ))).div_const (sin θ))
      exact this
    have dg : HasDerivAt (gL θ a b) ((a1 t - cos θ * b1 t) / sin θ - b2 t) t := by
      have := (((da1 t ht).sub ((db1 t ht).const_mul (cos θ))).div_const (sin θ)).sub (db2 t ht)
      exact this
    exact (((da1 t ht).mul df).sub ((db1 t ht).mul dg)).congr_deriv (by simp only [hHd]; ring)
  -- integrands
  set Yi : ℝ → ℝ := fun t => y1 θ a b t * Y2d t - y2 θ a b t * Y1d t with hYi
  set Ai : ℝ → ℝ := fun t => A1 θ a t * ((a t + a2 t) * sin (θ + t)) -
    A2 θ a t * ((a t + a2 t) * cos (θ + t)) with hAi
  set Ci : ℝ → ℝ := fun t => C1 θ b t * ((b t + b2 t) * sin t) -
    C2 θ b t * ((b t + b2 t) * cos t) with hCi
  set Fi : ℝ → ℝ := fun t => fL θ a b t ^ 2 + gL θ a b t ^ 2 with hFi
  have hγ0 := hγ.le
  have eY : J γ (y1 θ a b) (y2 θ a b) = (1 / 2) * ∫ t in (0 : ℝ)..γ, Yi t := by
    rw [J]; congr 1
    exact integral_congr_Ioo hγ0 fun t ht => by rw [(dY1 t ht).deriv, (dY2 t ht).deriv]
  have eA : J γ (A1 θ a) (A2 θ a) = (1 / 2) * ∫ t in (0 : ℝ)..γ, Ai t := by
    rw [J]; congr 1
    exact integral_congr_Ioo hγ0 fun t ht => by rw [(dA1 t ht).deriv, (dA2 t ht).deriv]
  have eC : J γ (C1 θ b) (C2 θ b) = (1 / 2) * ∫ t in (0 : ℝ)..γ, Ci t := by
    rw [J]; congr 1
    exact integral_congr_Ioo hγ0 fun t ht => by rw [(dC1 t ht).deriv, (dC2 t ht).deriv]
  -- the pointwise identity
  have hpt : ∀ t, Ci t + Ai t = 2 * Yi t - Fi t + Hd t := fun t => by
    have key := alg_core (sin θ) (cos θ) (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (a t) (a1 t)
      (a2 t) (b t) (b1 t) (b2 t) (sin θ)⁻¹ (by rw [sin_add]) (by rw [cos_add])
      (mul_inv_cancel₀ hs0) (sin_sq_add_cos_sq t) (sin_sq_add_cos_sq θ)
    simp only [hCi, hAi, hYi, hFi, hHd, hY1d, hY2d, C1, C2, A1, A2, y1, y2, fL, gL, crs] at key ⊢
    linear_combination key
  -- integrability and the fundamental theorem
  have ii : ∀ F : ℝ → ℝ, ContinuousOn F (Icc 0 γ) → IntervalIntegrable F volume 0 γ :=
    fun F hF => hF.intervalIntegrable_of_Icc hγ0
  have cfL : ContinuousOn (fL θ a b) (Icc 0 γ) := by
    unfold fL; simp only [← ha1]; fun_prop
  have cgL : ContinuousOn (gL θ a b) (Icc 0 γ) := by
    unfold gL; simp only [← hb1]; fun_prop
  have iY : IntervalIntegrable Yi volume 0 γ :=
    ii _ (by simp only [hYi, hY1d, hY2d, y1, y2]; fun_prop)
  have iA : IntervalIntegrable Ai volume 0 γ := ii _ (by simp only [hAi, A1, A2, ← ha1]; fun_prop)
  have iC : IntervalIntegrable Ci volume 0 γ := ii _ (by simp only [hCi, C1, C2, ← hb1]; fun_prop)
  have iF : IntervalIntegrable Fi volume 0 γ := ii _ (by simp only [hFi]; fun_prop)
  have iHd : IntervalIntegrable Hd volume 0 γ := ii _ (by simp only [hHd]; fun_prop)
  have hHint : ∫ t in (0 : ℝ)..γ, Hd t = H γ - H 0 :=
    integral_eq_sub_of_hasDerivAt_of_le hγ0 (by simp only [hH]; fun_prop) dH iHd
  have hsum : (∫ t in (0 : ℝ)..γ, Ci t) + ∫ t in (0 : ℝ)..γ, Ai t =
      2 * (∫ t in (0 : ℝ)..γ, Yi t) - (∫ t in (0 : ℝ)..γ, Fi t) + (H γ - H 0) := by
    have : ∫ t in (0 : ℝ)..γ, (Ci t + Ai t) = ∫ t in (0 : ℝ)..γ, (2 * Yi t - Fi t + Hd t) :=
      integral_congr fun t _ => hpt t
    rw [integral_add iC iA] at this
    rw [this, integral_add ((iY.const_mul 2).sub iF) iHd, integral_sub (iY.const_mul 2) iF,
      intervalIntegral.integral_const_mul, hHint]
  -- the end terms, the joins and the tip
  have hcγ : cos γ = -cos θ := by rw [hγdef, cos_pi_sub]
  have hsγ : sin γ = sin θ := by rw [hγdef, sin_pi_sub]
  have hθγ' : θ + γ = π := by rw [hγdef]; ring
  have hbd : (1 / 2) * (H γ - H 0) +
      (1 / 2) * (crs (y1 θ a b γ) (y2 θ a b γ) (C1 θ b 0) (C2 θ b 0) +
        crs (C1 θ b γ) (C2 θ b γ) (V1 θ a b) (V2 θ a b) +
        crs (V1 θ a b) (V2 θ a b) (A1 θ a 0) (A2 θ a 0) +
        crs (A1 θ a γ) (A2 θ a γ) (y1 θ a b 0) (y2 θ a b 0)) =
      -(sin θ / (4 * |cos θ|) * lam θ a b ^ 2) := by
    have e : (1 / 2) * (H γ - H 0) +
        (1 / 2) * (crs (y1 θ a b γ) (y2 θ a b γ) (C1 θ b 0) (C2 θ b 0) +
          crs (C1 θ b γ) (C2 θ b γ) (V1 θ a b) (V2 θ a b) +
          crs (V1 θ a b) (V2 θ a b) (A1 θ a 0) (A2 θ a 0) +
          crs (A1 θ a γ) (A2 θ a γ) (y1 θ a b 0) (y2 θ a b 0)) -
        -(sin θ / (4 * |cos θ|) * lam θ a b ^ 2) =
        (a 0 - b γ) ^ 2 * (sin θ ^ 2 + cos θ ^ 2 - 1) / (4 * cos θ * sin θ) := by
      simp only [hH, fL, gL, crs, y1, y2, C1, C2, A1, A2, V1, V2, lam, hθγ', sin_pi, cos_pi,
        hcγ, hsγ, add_zero, sin_zero, cos_zero, haγ, hb0, ← hγdef]
      rw [abs_of_neg hc]
      have hc0 : cos θ ≠ 0 := hc.ne
      field_simp
      ring
    rw [sin_sq_add_cos_sq, sub_self, mul_zero, zero_div] at e
    linarith
  rw [Q2, eY, eA, eC]
  linarith [hsum, hbd]

/-- `e₁ · y′ = f` (17.2). -/
theorem alg_e1 (s c st ct sT cT a a1 b b1 iv : ℝ) (hsT : sT = s * ct + c * st)
    (hcT : cT = c * ct - s * st) (hiv : s * iv = 1) (ht : st ^ 2 + ct ^ 2 = 1)
    (hs : s ^ 2 + c ^ 2 = 1) :
    (a1 * ct - a * st - (b1 * cT - b * sT)) * iv * sT -
        (a1 * st + a * ct - (b1 * sT + b * cT)) * iv * cT = a1 + (b - c * a) * iv := by
  subst hsT hcT
  linear_combination ((a1 + b * s) * (ct ^ 2 + st ^ 2) - b * s) * hiv +
    (-a * c * iv + a1 + b * c ^ 2 * iv + b * s) * ht + (b * iv) * hs

/-- `e₂ · y′ = −g` (17.2). -/
theorem alg_e2 (s c st ct sT cT a a1 b b1 iv : ℝ) (hsT : sT = s * ct + c * st)
    (hcT : cT = c * ct - s * st) (hiv : s * iv = 1) (ht : st ^ 2 + ct ^ 2 = 1) :
    (a1 * ct - a * st - (b1 * cT - b * sT)) * iv * st -
        (a1 * st + a * ct - (b1 * sT + b * cT)) * iv * ct = -((a - c * b) * iv - b1) := by
  subst hsT hcT
  linear_combination (b1 * (ct ^ 2 + st ^ 2)) * hiv + (-a * iv + b * c * iv + b1) * ht

/-- **`Q₂(L) = Ψ(y_L)`** (Section 17.7, from Lemma 17.5.3): for `L = (a, b) ∈ H₀`, the outer
corner `y_L` is a Lipschitz curve with `y₂(0) = y₂(γ) = 0`, `e₁ · y_L′ = f`, `e₂ · y_L′ = −g`,
and `Q₂(L)` equals the form `Ψ(y_L)` of (17.16) (`Concavity.Psi`). -/
theorem Q2_eq_Psi (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc 0 (π - θ))) (hb : ContDiffOn ℝ 2 b (Icc 0 (π - θ)))
    (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) :
    y2 θ a b 0 = 0 ∧ y2 θ a b (π - θ) = 0 ∧ Concavity.LipI (π - θ) (y1 θ a b) ∧
      Concavity.LipI (π - θ) (y2 θ a b) ∧ Q2 θ a b = Concavity.Psi θ (y1 θ a b) (y2 θ a b) := by
  have hpi := pi_pos
  have hγ : 0 < π - θ := by linarith
  have hs0 : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  have hθγ : θ + (π - θ) = π := by ring
  obtain ⟨hlam, hQ⟩ := lemma1753 h0 h1 ha hb haγ hb0
  have ha1 : ContDiffOn ℝ 1 a (Icc 0 (π - θ)) := ha.of_le (by norm_num)
  have hb1 : ContDiffOn ℝ 1 b (Icc 0 (π - θ)) := hb.of_le (by norm_num)
  refine ⟨by simp [y2, hb0], by simp [y2, hθγ, haγ], Concavity.LipI.of_contDiffOn
    (by unfold y1; fun_prop), Concavity.LipI.of_contDiffOn (by unfold y2; fun_prop), ?_⟩
  obtain ⟨-, -, -, da1, -⟩ := reg_of_contDiffOn hγ ha
  obtain ⟨-, -, -, db1, -⟩ := reg_of_contDiffOn hγ hb
  have hsT : ∀ t, HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := fun t => by
    have := ((hasDerivAt_id t).const_add θ).sin; simpa using this
  have hcT : ∀ t, HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := fun t => by
    have := ((hasDerivAt_id t).const_add θ).cos; simpa using this
  set a1 := d1 θ a with ha1'
  set b1 := d1 θ b with hb1'
  have dY1 : ∀ t ∈ Ioo 0 (π - θ), deriv (y1 θ a b) t =
      (a1 t * cos t - a t * sin t - (b1 t * cos (θ + t) - b t * sin (θ + t))) / sin θ :=
    fun t ht => by
      have := (((da1 t ht).mul (hasDerivAt_cos t)).sub ((db1 t ht).mul (hcT t))).div_const
        (sin θ)
      exact (this.congr_deriv (by ring)).deriv
  have dY2 : ∀ t ∈ Ioo 0 (π - θ), deriv (y2 θ a b) t =
      (a1 t * sin t + a t * cos t - (b1 t * sin (θ + t) + b t * cos (θ + t))) / sin θ :=
    fun t ht => by
      have := (((da1 t ht).mul (hasDerivAt_sin t)).sub ((db1 t ht).mul (hsT t))).div_const
        (sin θ)
      exact (this.congr_deriv (by ring)).deriv
  have hint : ∫ t in (0 : ℝ)..(π - θ),
      ((deriv (y1 θ a b) t * sin (θ + t) - deriv (y2 θ a b) t * cos (θ + t)) ^ 2 +
        (deriv (y1 θ a b) t * sin t - deriv (y2 θ a b) t * cos t) ^ 2) =
      ∫ t in (0 : ℝ)..(π - θ), (fL θ a b t ^ 2 + gL θ a b t ^ 2) := by
    refine integral_congr_Ioo hγ.le fun t ht => ?_
    rw [dY1 t ht, dY2 t ht]
    have k1 := alg_e1 (sin θ) (cos θ) (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (a t) (a1 t)
      (b t) (b1 t) (sin θ)⁻¹ (by rw [sin_add]) (by rw [cos_add]) (mul_inv_cancel₀ hs0)
      (sin_sq_add_cos_sq t) (sin_sq_add_cos_sq θ)
    have k2 := alg_e2 (sin θ) (cos θ) (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (a t) (a1 t)
      (b t) (b1 t) (sin θ)⁻¹ (by rw [sin_add]) (by rw [cos_add]) (mul_inv_cancel₀ hs0)
      (sin_sq_add_cos_sq t)
    simp only [div_eq_mul_inv] at k1 k2 ⊢
    simp only [fL, gL, div_eq_mul_inv, ← ha1', ← hb1']
    rw [k1, k2]
    ring
  rw [hQ, Concavity.Psi, J, hint, ← hlam]
  ring

end AngledSofa.Obtuse.L1753
