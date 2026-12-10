import SofaProof.Acute.Arms

/-!
# Cross-track interfaces for the acute-angle proof (§3.4 of `docs/PART2_PLAN.md`)

Each statement below is a result of the paper that one track proves and another track uses. It
is stated as a named `Prop`, cited by its printed number, and taken as a hypothesis by its
consumers until its owner discharges it. No statement here is assumed as an axiom.

Every statement is quantified over the standing hypotheses `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`), or
over the printed range of `θ`, and is the printed result (or, where noted, the part of it that
the consumers need).

## Contents

* Chapter 5 (track T1): `Thm524`, `Thm534`, `Thm536`, `Lemma533`, `Prop554`, `Thm555a`,
  `Thm555b`, `Lemma561Cap`, `Lemma561`.
* Chapter 6 (track T2): `Thm654`, `Thm663a`, `Thm663aMirror`, `Thm663b`, `Thm663c`,
  `Thm663cLim`.
* Chapter 7 (tracks T3, T3′): `Prop732`, `Thm743`, `Lemma741`, `Lemma741Eq`, `Lemma742`.
* Chapter 8 (track T4): `Thm812a`, `Thm812b`, with the functionals `curveJ`, `WIθ`, `Qone`
  of Definition 8.1.1.
* Chapter 10 (track T7′): `Thm1051Bounds`.
* Chapter 11 (track T8): `SofaConstantLeArea`, `Thm1131`.

Proved compositions: `IsBalancedMaxCapθ.isDefectLimit` (from Theorem 6.5.4),
`IsDefectLimit.densityBounds`, `IsDefectLimit.curvBounds`, `IsBalancedMaxCapθ.curvBounds`,
`Thm1131.sofaConstantLeArea`.

The Chapter 9 statements (Theorems 9.4.7, 9.5.4, Corollary 9.6.6) need the triple class `L_θ`
and the functional `Q_θ` of Definition 9.5.1; they are owned by track T6 and are not frozen here
(see §3.4 of the plan).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Chapter 5: monotone sofas and caps (track T1) -/

/-- **Theorem 5.2.4.** For a sofa `S` rotating by `ω` in standard position, `I(S)` is
connected. -/
def Thm524 : Prop :=
  ∀ θ ω (S : Set ℝ²), Setup θ ω → IsStdSofa θ ω S → IsConnected (monoHull θ ω S)

/-- **Theorem 5.3.4.** For `S` as in Definition 5.2.1, `C(S)` is an ω-cap. -/
def Thm534 : Prop :=
  ∀ θ ω (S : Set ℝ²), Setup θ ω → IsStdSofa θ ω S → IsCapθ θ ω (capOf θ ω S)

/-- **Theorem 5.3.6** (structure). For `S` as in Definition 5.2.1 with cap `K = C(S)`,
`I(S) = K \ N(K)`. -/
def Thm536 : Prop :=
  ∀ θ ω (S : Set ℝ²), Setup θ ω → IsStdSofa θ ω S →
    monoHull θ ω S = capOf θ ω S \ nicheθ θ ω (capOf θ ω S)

/-- **Lemma 5.3.3** (mirror symmetry). If `K` is an ω-cap, so is `RK`, its supports satisfy
`a_{RK}(t) = b_K(ω − t)` and `b_{RK}(t) = a_K(ω − t)`, and `N(RK) = R N(K)`. -/
def Lemma533 : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsCapθ θ ω K →
    IsCapθ θ ω (mirrorθ θ ω '' K) ∧
    (∀ t, supportFn (mirrorθ θ ω '' K) (al θ t) = supportFn K (be (ω - t)) ∧
      supportFn (mirrorθ θ ω '' K) (be t) = supportFn K (al θ (ω - t))) ∧
    nicheθ θ ω (mirrorθ θ ω '' K) = mirrorθ θ ω '' nicheθ θ ω K

/-- **Proposition 5.5.4** (connectedness criterion). For an ω-cap `K` the following are
equivalent: (1) `N(K) ⊆ K`; (2) `N(K) ⊆ K \ δK`; (3) for every `t ∈ (0, ω)`, `q_K(t) ∉ Υ°` or
`q_K(t) ∈ K`; (4) `K \ N(K)` is connected. -/
def Prop554 : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsCapθ θ ω K →
    List.TFAE [nicheθ θ ω K ⊆ K,
      nicheθ θ ω K ⊆ K \ upperBdryθ θ ω K,
      ∀ t ∈ Ioo 0 ω, innerC θ K t ∉ interior (fanθ θ ω) ∨ innerC θ K t ∈ K,
      IsConnected (K \ nicheθ θ ω K)]

/-- **Theorem 5.5.5(a)** (monotone reduction), without the motion: if `K` is an ω-cap with
`N(K) ⊆ K`, then `S = K \ N(K)` is a monotone sofa rotating by `ω` in standard position, with
cap `K` and area `A(K)`. (The motion is Theorem 5.2.5, used only through `SofaConstantLeArea`
and the lower bounds.) -/
def Thm555a : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsCapθ θ ω K → nicheθ θ ω K ⊆ K →
    IsStdSofa θ ω (K \ nicheθ θ ω K) ∧ capOf θ ω (K \ nicheθ θ ω K) = K ∧
    monoHull θ ω (K \ nicheθ θ ω K) = K \ nicheθ θ ω K ∧
    (volume (K \ nicheθ θ ω K)).toReal = areaθ θ ω K

/-- **Theorem 5.5.5(b).** If `S` is a sofa rotating by `ω` in standard position, then its cap
`K = C(S)` satisfies `N(K) ⊆ K` and `S ⊆ K \ N(K)`, so `|S| ≤ A(K)`. -/
def Thm555b : Prop :=
  ∀ θ ω (S : Set ℝ²), Setup θ ω → IsStdSofa θ ω S →
    nicheθ θ ω (capOf θ ω S) ⊆ capOf θ ω S ∧
    S ⊆ capOf θ ω S \ nicheθ θ ω (capOf θ ω S) ∧
    (volume S).toReal ≤ areaθ θ ω (capOf θ ω S)

/-- **Lemma 5.6.1** (the θ-Hammersley sofa), at the level of caps: a θ-cap containing its niche
with `A(K) ≥ H(θ)`. -/
def Lemma561Cap : Prop :=
  ∀ θ, 0 < θ → θ ≤ π / 2 →
    ∃ K, IsCapθ θ θ K ∧ nicheθ θ θ K ⊆ K ∧ hammersleyH θ ≤ areaθ θ θ K

/-- **Lemma 5.6.1** (the θ-Hammersley sofa): `μ(θ) ≥ H(θ)`. -/
def Lemma561 : Prop :=
  ∀ θ, 0 < θ → θ ≤ π / 2 → ENNReal.ofReal (hammersleyH θ) ≤ sofaConstant θ

/-! ## Chapter 6: balanced maximum caps (track T2) -/

/-- **Theorem 6.5.4.** Every maximum polygon cap is balanced. -/
def Thm654 : Prop :=
  ∀ θ ω (Θ : Finset ℝ) (K : Set ℝ²), Setup θ ω → IsAngleSet ω Θ →
    IsMaxPolyCapθ θ ω Θ K → IsBalancedθ θ ω Θ K

/-- **Theorem 6.6.3(a)**, existence: balanced maximum ω-caps exist. -/
def Thm663a : Prop := ∀ θ ω, Setup θ ω → ∃ K, IsBalancedMaxCapθ θ ω K

/-- **Theorem 6.6.3(a)**, symmetry: the mirror image of a balanced maximum ω-cap is one. -/
def Thm663aMirror : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsBalancedMaxCapθ θ ω K →
    IsBalancedMaxCapθ θ ω (mirrorθ θ ω '' K)

/-- **Theorem 6.6.3(b).** Every balanced maximum ω-cap satisfies `N(K) ⊆ K`. -/
def Thm663b : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsBalancedMaxCapθ θ ω K → nicheθ θ ω K ⊆ K

/-- **Theorem 6.6.3(c)**, maximality: every balanced maximum ω-cap maximizes `A` over all
ω-caps. -/
def Thm663c : Prop :=
  ∀ θ ω (K K' : Set ℝ²), Setup θ ω → IsBalancedMaxCapθ θ ω K → IsCapθ θ ω K' →
    areaθ θ ω K' ≤ areaθ θ ω K

/-- **Theorem 6.6.3(c)**, convergence: along any defining sequence of a balanced maximum
ω-cap, `A_{Θ_{n_i}}(K_i) → A(K)`. -/
def Thm663cLim : Prop :=
  ∀ θ ω (K : Set ℝ²) (n : ℕ → ℕ) (Ks : ℕ → Set ℝ²), Setup θ ω → IsCapθ θ ω K →
    StrictMono n → (∀ i, 1 < n i ∧ ∃ k : ℕ, n i = 2 ^ k) →
    (∀ i, IsMaxPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i)) →
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
    Tendsto (fun i => polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i)) atTop (𝓝 (areaθ θ ω K))

/-- By Theorem 6.5.4, every balanced maximum ω-cap satisfies the hypotheses of
Proposition 7.3.2: its defining maximum polygon caps are balanced, so their total defects
vanish. -/
theorem IsBalancedMaxCapθ.isDefectLimit (h654 : Thm654) {θ ω : ℝ} {K : Set ℝ²}
    (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K) : IsDefectLimit θ ω K := by
  obtain ⟨hcap, n, Ks, hmono, hn, hmax, hlim⟩ := hK
  refine ⟨hcap, n, Ks, hmono, hn, fun i => (hmax i).1, hlim, ?_⟩
  have h0 : ∀ i, totalDefectθ θ ω (uniformAngles ω (n i)) (Ks i) = 0 := fun i =>
    (h654 θ ω _ _ hs (uniformAngles_isAngleSet hs.ω_pos (hn i).1) (hmax i)).totalDefectθ_eq_zero
  simp only [h0]
  exact tendsto_const_nhds

/-! ## Chapter 7: injectivity of the corner path (tracks T3, T3′) -/

/-- **Proposition 7.3.2** (curvature densities): every cap as in its hypotheses
(`IsDefectLimit`) satisfies `DensityBounds`. -/
def Prop732 : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsDefectLimit θ ω K → DensityBounds θ ω K

/-- **Theorem 7.4.3** (injectivity), with Proposition 7.3.2: every cap as in Proposition 7.3.2
satisfies `f, g ≥ 1/s` on `[0, ω]`, `f > 1/s` on `(0, ω]` and `g > 1/s` on `[0, ω)`. -/
def Thm743 : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsDefectLimit θ ω K → CurvBounds θ ω K

theorem IsDefectLimit.densityBounds (h : Prop732) {θ ω : ℝ} {K : Set ℝ²} (hs : Setup θ ω)
    (hK : IsDefectLimit θ ω K) : DensityBounds θ ω K := h θ ω K hs hK

theorem IsDefectLimit.curvBounds (h : Thm743) {θ ω : ℝ} {K : Set ℝ²} (hs : Setup θ ω)
    (hK : IsDefectLimit θ ω K) : CurvBounds θ ω K := h θ ω K hs hK

/-- Every balanced maximum ω-cap satisfies the curvature bounds (Theorems 6.5.4 and 7.4.3). -/
theorem IsBalancedMaxCapθ.curvBounds (h654 : Thm654) (h743 : Thm743) {θ ω : ℝ} {K : Set ℝ²}
    (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K) : CurvBounds θ ω K :=
  (hK.isDefectLimit h654 hs).curvBounds h743 hs

/-- `T* = ∫_0^{π/2} dϕ / (b + a sin 2ϕ)`, the time for `ϕ' = b + a sin(2ϕ)` to advance from `0` to
`π/2` (Lemma 7.4.1; used only when `a + b > 0`, `b > 0`, where the integrand is positive). -/
def quarterTime (a b : ℝ) : ℝ := ∫ ϕ in (0 : ℝ)..(π / 2), 1 / (b + a * sin (2 * ϕ))

/-- **Lemma 7.4.1** (quarter-turn comparison), main part. Let `U, V ≥ 0` be absolutely
continuous on `[0, T]` with `U(0) = V(T) = 0` and `U' ≤ aU + bV`, `−V' ≤ aV + bU` almost
everywhere, where `b > 0`. If `T < T*` (`T* = ∞` when `a + b ≤ 0`), then `U = V = 0`. -/
def Lemma741 : Prop :=
  ∀ (a b T : ℝ) (U V : ℝ → ℝ), 0 < b → 0 ≤ T →
    AbsolutelyContinuousOnInterval U 0 T → AbsolutelyContinuousOnInterval V 0 T →
    (∀ t ∈ Icc 0 T, 0 ≤ U t ∧ 0 ≤ V t) → U 0 = 0 → V T = 0 →
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv U t ≤ a * U t + b * V t) →
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → -deriv V t ≤ a * V t + b * U t) →
    (a + b ≤ 0 ∨ T < quarterTime a b) →
    ∀ t ∈ Icc 0 T, U t = 0 ∧ V t = 0

/-- **Lemma 7.4.1**, equality case. Under the hypotheses of `Lemma741` with `a + b > 0` and
`T = T*`, a nonzero pair satisfies both inequalities with equality almost everywhere and is
strictly positive in the interior. -/
def Lemma741Eq : Prop :=
  ∀ (a b T : ℝ) (U V : ℝ → ℝ), 0 < b → 0 ≤ T →
    AbsolutelyContinuousOnInterval U 0 T → AbsolutelyContinuousOnInterval V 0 T →
    (∀ t ∈ Icc 0 T, 0 ≤ U t ∧ 0 ≤ V t) → U 0 = 0 → V T = 0 →
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → deriv U t ≤ a * U t + b * V t) →
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → -deriv V t ≤ a * V t + b * U t) →
    0 < a + b → T = quarterTime a b → (∃ t ∈ Icc 0 T, U t ≠ 0 ∨ V t ≠ 0) →
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      deriv U t = a * U t + b * V t ∧ -deriv V t = a * V t + b * U t) ∧
    ∀ t ∈ Ioo 0 T, 0 < U t ∧ 0 < V t

/-- `D_z(v) = (1 + z + (1 − z) v²)/2` (Lemma 7.4.2). -/
def meanD (z v : ℝ) : ℝ := (1 + z + (1 - z) * v ^ 2) / 2

/-- `M(z) = (∫_0^1 dv / D_z(v))⁻¹` (Lemma 7.4.2). -/
def meanM (z : ℝ) : ℝ := (∫ v in (0 : ℝ)..1, 1 / meanD z v)⁻¹

/-- **Lemma 7.4.2** (mean speed of a projected arc). `M(cos y) = sin y / y` for
`0 < y ≤ π/2` and `M(1) = 1`; `M` is increasing and concave on `[0, 1]` with tangent `(2 + z)/3`
at `z = 1`; and on `[0, 1]`, `M'/M ≥ 1/(2 + z)` and `(2 + z)/M(z) ≤ 2/M(0) = π`. -/
def Lemma742 : Prop :=
  (∀ y ∈ Ioc 0 (π / 2), meanM (cos y) = sin y / y) ∧ meanM 1 = 1 ∧
    StrictMonoOn meanM (Icc 0 1) ∧ ConcaveOn ℝ (Icc 0 1) meanM ∧
    HasDerivAt meanM (1 / 3) 1 ∧
    ∀ z ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ meanM z ∧
      1 / (2 + z) ≤ deriv meanM z / meanM z ∧ (2 + z) / meanM z ≤ π

/-! ## Chapter 8: the one-phase regime (track T4) -/

/-- `J(x|[a, b]) = ½ ∫_a^b x(t) × x'(t) dt`, the signed area swept by a Lipschitz path
(Definition 8.1.1). -/
def curveJ (x : ℝ → ℝ²) (a b : ℝ) : ℝ := (1 / 2) * ∫ t in a..b, cross (x t) (deriv x t)

/-- **Definition 8.1.1.** The weak injectivity condition (WI): `t ↦ q_K(t) · (1, 0)` is
nonincreasing on `[0, ω]`. -/
def WIθ (θ ω : ℝ) (K : Set ℝ²) : Prop := AntitoneOn (fun t => innerC θ K t 0) (Icc 0 ω)

/-- **Definition 8.1.1.** The quadratic functional `Q(K) = |K| − J(q_K)`. -/
def Qone (θ ω : ℝ) (K : Set ℝ²) : ℝ := (volume K).toReal - curveJ (innerC θ K) 0 ω

/-- **Theorem 8.1.2(a)** (conditional upper bound): for `θ ∈ (0, π/2)`, every θ-cap has
`Q(K) ≤ A₁(θ)`. -/
def Thm812a : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ < π / 2 → IsCapθ θ θ K → Qone θ θ K ≤ A₁ θ

/-- **Theorem 8.1.2(b)** (Lemma 8.2.1): for `θ ∈ (0, π/2)`, every θ-cap satisfying (WI) has
`A(K) ≤ Q(K)`. -/
def Thm812b : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ < π / 2 → IsCapθ θ θ K → WIθ θ θ K → areaθ θ θ K ≤ Qone θ θ K

/-! ## Chapter 10: the five-phase regime (track T7′) -/

/-- **Theorem 10.5.1** (existence), with its bounds: for `φ* < θ ≤ π/2` there is a solution
`(φ, ψ)` (with its phase-I constant `λ`) of the matching equations with `0 < φ < ψ < θ/2`, and
`sφ ≤ ψ²/4 · (1 − c − 2ψ/3) ≤ (1 − c)³/12`, `sφ < (1 − c)/16` and `ψ + φ < θ/2` (V1). (The
real-analyticity and the limit as `θ ↓ φ*` are not needed downstream.) -/
def Thm1051Bounds : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∃ φ ψ lam, GerverTypeRoot θ φ ψ lam ∧
    sin θ * φ ≤ ψ ^ 2 / 4 * (1 - cos θ - 2 * ψ / 3) ∧
    ψ ^ 2 / 4 * (1 - cos θ - 2 * ψ / 3) ≤ (1 - cos θ) ^ 3 / 12 ∧
    sin θ * φ < (1 - cos θ) / 16 ∧ ψ + φ < θ / 2

/-! ## Chapter 11: reduction to monotone rotation (track T8) -/

/-- **Theorem 11.3.1**, upper half: for `0 < θ ≤ π/2` and any balanced maximum θ-cap `K*`,
`μ(θ) ≤ A(K*)`. -/
def SofaConstantLeArea : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → IsBalancedMaxCapθ θ θ K →
    sofaConstant θ ≤ ENNReal.ofReal (areaθ θ θ K)

/-- **Theorem 11.3.1** (reduction to monotone rotation): for `0 < θ ≤ π/2` and any balanced
maximum θ-cap `K*`, `μ(θ) = A(K*)`. -/
def Thm1131 : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → IsBalancedMaxCapθ θ θ K →
    sofaConstant θ = ENNReal.ofReal (areaθ θ θ K)

theorem Thm1131.sofaConstantLeArea (h : Thm1131) : SofaConstantLeArea :=
  fun θ K h0 h1 hK => (h θ K h0 h1 hK).le

end AngledSofa.Acute
