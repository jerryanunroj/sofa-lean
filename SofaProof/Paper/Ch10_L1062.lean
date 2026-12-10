import SofaProof.Paper.Ch13_L1325
import SofaProof.Paper.Ch08_L851
import SofaProof.Paper.Ch08_L852

/-!
# Lemma 10.6.2: clearance on the core and the adjacent tail (general form)

**Lemma 10.6.2 (Clearance on the core and the adjacent tail).** Use `0 < θ < π`,
`0 < φ < ψ < χ = θ − φ` and `L = χ − ψ`, for either five-phase pattern (the order of `ψ` and
`θ − ψ` plays no role). Let the arms be continuous and piecewise `C¹`. Suppose `L ≤ π/2`,
`E_D(ψ) = q(χ)` and `F` is strictly increasing on `[φ, χ]`. Assume that `ρ_β` equals `1/2`,
`(1 + F)/2` and `F` on the successive intervals cut out by `0, φ, ψ, χ`. Then
`F(ψ) < 1 < G(φ)` and `0 < sF(φ) ≤ (G(φ) − 1) sin L` (10.4). For `0 ≤ t ≤ χ`:
(i) `B_{E_D(x)}(t) ≥ 0` for `0 ≤ x ≤ ψ`, with equality only for `x = t` or `(t, x) = (χ, ψ)`;
(ii) `B_{q(x)}(t) ≥ 0` for `max(t, φ) ≤ x ≤ χ`, with equality only for `x = t` or
`(t, x) = (ψ, χ)`.

Here `B_p(t) = (p − q(t)) · u_β(t)` is `clearanceB` (`= bval + 1`, `clearanceB_eq`).

## Formalization

The hypotheses are the structure `Hyp1062 θ φ ψ f f' S`. "Piecewise `C¹`" is taken in the
weaker form used by Lemma 13.2.5 (`Ch13.lemma_13_2_5_BED`): `f` continuous, with derivative
`f'` at every point of `(0, θ)` off a countable set `S`, and `f'` integrable on `[0, θ]`. The
radius `ρ_β = g' + (f + c g)/s` is `Ch13.rhoBeta θ f f'`; the phase-table clauses are required
wherever `g = f(θ − ·)` is differentiable. Nothing about `F, G` outside these hypotheses is used.

The proof follows the paper. `Γ(t) = B_{q(χ)}(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx` on `[ψ, χ]`
(`gamma_eq`, (10.5)); `Γ'(χ) = −sF(φ)` (`gammaD_chi`, from the junction read as moment identities
`moment_eq`); Lemma 8.5.2 (`Paper.lemma852`) gives (10.4) and `Γ > 0` on `(ψ, χ)` (`signs`,
`l852`). Part (i) integrates `d/dx B_{E_D(x)}(t) = (1 − ρ_β(x)) sin(x − t)` (`part_i`); part (ii)
applies Lemma 8.5.1 (`Paper.lemma851`) on `[max(t, φ), χ]` and checks the endpoints (`part_ii`).
The main statement is `Paper.lemma1062`.
-/
noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology FiveSofa Ch13

/-! ### Integrals of functions known off a countable set -/

theorem l1062_ae_off {T : Set ℝ} (hT : T.Countable) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ r ∂volume, r ∈ uIoc a b → r ∈ Ioo a b ∧ r ∉ T := by
  have hT' : (T ∪ {b}).Countable := hT.union (countable_singleton b)
  have h0 : ∀ᵐ r ∂volume, r ∉ T ∪ {b} :=
    measure_eq_zero_iff_ae_notMem.1 (hT'.measure_zero volume)
  filter_upwards [h0] with r hr hrI
  rw [uIoc_of_le hab] at hrI
  exact ⟨⟨hrI.1, lt_of_le_of_ne hrI.2 fun e => hr (Or.inr e)⟩, fun h => hr (Or.inl h)⟩

/-- Two functions equal on `(a, b)` off a countable set have the same integral. -/
theorem l1062_integral_congr {g₁ g₂ : ℝ → ℝ} {T : Set ℝ} (hT : T.Countable) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ r ∈ Ioo a b, r ∉ T → g₁ r = g₂ r) :
    ∫ r in a..b, g₁ r = ∫ r in a..b, g₂ r := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [l1062_ae_off hT hab] with r hr hrI
  exact h r (hr hrI).1 (hr hrI).2

/-- A function positive on `(a, b)` off a countable set has positive integral. -/
theorem l1062_integral_pos {g : ℝ → ℝ} {T : Set ℝ} (hT : T.Countable) {a b : ℝ} (hab : a < b)
    (hi : IntervalIntegrable g volume a b) (h : ∀ r ∈ Ioo a b, r ∉ T → 0 < g r) :
    0 < ∫ r in a..b, g r := by
  classical
  set g' : ℝ → ℝ := fun r => if r ∈ T then 1 else g r
  have he : ∫ r in a..b, g r = ∫ r in a..b, g' r :=
    l1062_integral_congr hT hab.le fun r _ hr => by simp [g', hr]
  have hi' : IntervalIntegrable g' volume a b := by
    refine hi.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [l1062_ae_off hT hab.le] with r hr hrI
    simp [g', (hr hrI).2]
  rw [he]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi' (fun r hr => ?_) hab
  by_cases hrT : r ∈ T
  · simp [g', hrT]
  · simp only [g', hrT, if_false]; exact h r hr hrT

/-- A function nonnegative on `(a, b)` off a countable set has nonnegative integral. -/
theorem l1062_integral_nonneg {g : ℝ → ℝ} {T : Set ℝ} (hT : T.Countable) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ r ∈ Ioo a b, r ∉ T → 0 ≤ g r) : 0 ≤ ∫ r in a..b, g r := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have hT' : (T ∪ {a, b}).Countable := hT.union ((countable_singleton b).insert a)
  have h0 : ∀ᵐ r ∂volume, r ∉ T ∪ {a, b} :=
    measure_eq_zero_iff_ae_notMem.1 (hT'.measure_zero volume)
  filter_upwards [h0] with r hr hrI
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hr
  exact h r ⟨lt_of_le_of_ne hrI.1 (Ne.symm hr.2.1), lt_of_le_of_ne hrI.2 hr.2.2⟩ hr.1


/-! ### The hypotheses of Lemma 10.6.2 -/

/-- The hypotheses of **Lemma 10.6.2**, for either five-phase pattern: `0 < θ < π`,
`0 < φ < ψ < χ = θ − φ`, `L = χ − ψ ≤ π/2`; the arm `f` is continuous, with derivative `f'` off a
countable set `S` of breaks in `(0, θ)` and `f'` integrable (piecewise `C¹`); the junction
`E_D(ψ) = q(χ)`; `F` strictly increasing on `[φ, χ]`; and `ρ_β = g' + (f + c g)/s`
(`Ch13.rhoBeta`) equals `1/2`, `(1 + F)/2`, `F` on `(0, φ)`, `(φ, ψ)`, `(ψ, χ)`, wherever `g` is
differentiable (that is, at `r` with `θ − r ∉ S`). -/
structure Hyp1062 (θ φ ψ : ℝ) (f f' : ℝ → ℝ) (S : Set ℝ) : Prop where
  h0 : 0 < θ
  hπ : θ < π
  hφ : 0 < φ
  hφψ : φ < ψ
  hψχ : ψ < θ - φ
  hL : θ - φ - ψ ≤ π / 2
  hf : Continuous f
  hS : S.Countable
  hd : ∀ r ∈ Ioo 0 θ \ S, HasDerivAt f (f' r) r
  hi : IntervalIntegrable f' volume 0 θ
  match1 : ED1 θ f ψ = Q1 θ f (θ - φ)
  match2 : ED2 θ f ψ = Q2 θ f (θ - φ)
  mono : StrictMonoOn (Fa θ f) (Icc φ (θ - φ))
  rho1 : ∀ r ∈ Ioo 0 φ, θ - r ∉ S → rhoBeta θ f f' r = 1 / 2
  rho2 : ∀ r ∈ Ioo φ ψ, θ - r ∉ S → rhoBeta θ f f' r = (1 + Fa θ f r) / 2
  rho3 : ∀ r ∈ Ioo ψ (θ - φ), θ - r ∉ S → rhoBeta θ f f' r = Fa θ f r

/-- `B_p(t) = (p − q(t)) · u_β(t)`. -/
def clearanceB (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -((x - Q1 θ f t) * sin t) + (y - Q2 θ f t) * cos t

theorem clearanceB_eq (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) :
    clearanceB θ f t x y = bval θ f t x y + 1 := by
  have := bval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  rw [bval_Q_self] at this
  rw [clearanceB]; linarith

/-- `Γ(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx` (equation (10.5)). -/
def gammaClear (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in ψ..t, sin (t - x) * (1 - Fa θ f x)

/-- The derivative of `Γ`: `Γ'(t) = ∫_ψ^t cos(t − x)(1 − F(x)) dx`. -/
def gammaClearD (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in ψ..t, cos (t - x) * (1 - Fa θ f x)

theorem l1062_split_sin {k : ℝ → ℝ} (hk : Continuous k) (ψ t : ℝ) :
    ∫ x in ψ..t, sin (t - x) * k x =
      sin t * (∫ x in ψ..t, k x * cos x) - cos t * ∫ x in ψ..t, k x * sin x := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sin_sub]; ring

theorem l1062_split_cos {k : ℝ → ℝ} (hk : Continuous k) (ψ t : ℝ) :
    ∫ x in ψ..t, cos (t - x) * k x =
      cos t * (∫ x in ψ..t, k x * cos x) + sin t * ∫ x in ψ..t, k x * sin x := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [cos_sub]; ring

theorem l1062_hasDerivAt_sin {k : ℝ → ℝ} (hk : Continuous k) (ψ t : ℝ) :
    HasDerivAt (fun t => ∫ x in ψ..t, sin (t - x) * k x) (∫ x in ψ..t, cos (t - x) * k x) t := by
  have h1 := ((show Continuous fun x => k x * cos x by fun_prop).integral_hasStrictDerivAt ψ
    t).hasDerivAt
  have h2 := ((show Continuous fun x => k x * sin x by fun_prop).integral_hasStrictDerivAt ψ
    t).hasDerivAt
  have e : (fun t => ∫ x in ψ..t, sin (t - x) * k x) = fun t =>
      sin t * (∫ x in ψ..t, k x * cos x) - cos t * ∫ x in ψ..t, k x * sin x :=
    funext fun t => l1062_split_sin hk ψ t
  rw [e, l1062_split_cos hk]
  refine (((hasDerivAt_sin t).mul h1).sub ((hasDerivAt_cos t).mul h2)).congr_deriv ?_
  ring

theorem l1062_hasDerivAt_cos {k : ℝ → ℝ} (hk : Continuous k) (ψ t : ℝ) :
    HasDerivAt (fun t => ∫ x in ψ..t, cos (t - x) * k x)
      (k t - ∫ x in ψ..t, sin (t - x) * k x) t := by
  have h1 := ((show Continuous fun x => k x * cos x by fun_prop).integral_hasStrictDerivAt ψ
    t).hasDerivAt
  have h2 := ((show Continuous fun x => k x * sin x by fun_prop).integral_hasStrictDerivAt ψ
    t).hasDerivAt
  have e : (fun t => ∫ x in ψ..t, cos (t - x) * k x) = fun t =>
      cos t * (∫ x in ψ..t, k x * cos x) + sin t * ∫ x in ψ..t, k x * sin x :=
    funext fun t => l1062_split_cos hk ψ t
  rw [e, l1062_split_sin hk]
  refine (((hasDerivAt_cos t).mul h1).add ((hasDerivAt_sin t).mul h2)).congr_deriv ?_
  linear_combination (k t) * sin_sq_add_cos_sq t

theorem l1062_split_shift {k : ℝ → ℝ} (hk : Continuous k) (a b t : ℝ) :
    ∫ x in a..b, k x * sin (x - t) =
      cos t * (∫ x in a..b, k x * sin x) - sin t * ∫ x in a..b, k x * cos x := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sin_sub]; ring

/-- The inner corner as a point of the plane. -/
def qPt (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Q1 θ f x • EuclideanSpace.single 0 1 + Q2 θ f x • EuclideanSpace.single 1 1

theorem inner_qPt (θ : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    inner ℝ (qPt θ f x) (Sofa.u (Acute.be t)) = -(Q1 θ f x * sin t) + Q2 θ f x * cos t := by
  rw [Sofa.inner_eq]
  simp [qPt, Acute.be, Sofa.u, cos_add_pi_div_two, sin_add_pi_div_two]

theorem clearanceB_eq_inner (θ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    clearanceB θ f t (Q1 θ f x) (Q2 θ f x) =
      inner ℝ (qPt θ f x) (Sofa.u (Acute.be t)) - inner ℝ (qPt θ f t) (Sofa.u (Acute.be t)) := by
  rw [inner_qPt, inner_qPt, clearanceB]; ring

theorem hasDerivAt_qPt {θ : ℝ} {f : ℝ → ℝ} (hs : sin θ ≠ 0) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (qPt θ f) ((1 : ℝ) • (Ga θ f x • Sofa.v (Acute.al θ x) +
      Fa θ f x • Sofa.v (Acute.be x))) x := by
  have h := ((hasDerivAt_Q1 hs hf x).smul_const (EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 2))).add ((hasDerivAt_Q2 hs hf x).smul_const
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
  refine h.congr_deriv ?_
  ext i; fin_cases i <;>
    simp [Sofa.v, Acute.al, Acute.be, sin_add, cos_add, sin_pi_div_two, cos_pi_div_two, sin_sub,
      cos_sub] <;> ring

theorem continuous_qPt {θ : ℝ} {f : ℝ → ℝ} (hs : sin θ ≠ 0) (hf : Continuous f) :
    Continuous (qPt θ f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_qPt hs hf x).continuousAt

namespace Hyp1062

variable {θ φ ψ : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (H : Hyp1062 θ φ ψ f f' S)
include H

set_option linter.unusedSectionVars false

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi H.h0 H.hπ

theorem hT : (S ∪ (fun r => θ - r) '' S).Countable := countable_breaks H.hS

theorem not_mem_of {r : ℝ} (hr : r ∉ S ∪ (fun r => θ - r) '' S) : θ - r ∉ S :=
  fun h => hr (Or.inr ⟨θ - r, h, by ring⟩)

theorem χpos : 0 < θ - φ := by linarith [H.hφ, H.hφψ, H.hψχ]
theorem χθ : θ - φ ≤ θ := by linarith [H.hφ]
theorem ψθ : ψ ≤ θ := by linarith [H.hφ, H.hψχ]

theorem contFa : Continuous (Fa θ f) := continuous_Fa H.hf

/-- `B_{E_D(x)}(t) = ∫_t^x (1 − ρ_β) sin(r − t)` (Lemma 13.2.5). -/
theorem BED_eq {t x : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ∈ Icc 0 θ) :
    bval θ f t (ED1 θ f x) (ED2 θ f x) + 1 =
      ∫ r in t..x, (1 - rhoBeta θ f f' r) * sin (r - t) :=
  lemma_13_2_5_BED H.h0 H.hs.ne' H.hf H.hS H.hd H.hi ht hx

theorem intInt (t : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 θ) (hb : b ∈ Icc 0 θ) :
    IntervalIntegrable (fun r => (1 - rhoBeta θ f f' r) * sin (r - t)) volume a b := by
  have h0 : IntervalIntegrable (fun r => (1 - rhoBeta θ f f' r) * sin (r - t)) volume 0 θ := by
    have hg := intervalIntegrable_f'_sub H.hi
    have hc : Continuous fun r => (1 - (f r + cos θ * f (θ - r)) / sin θ) * sin (r - t) := by
      have := H.hf; fun_prop
    have := (hc.intervalIntegrable 0 θ).add (hg.mul_continuousOn
      (g := fun r => sin (r - t)) (by fun_prop))
    refine this.congr fun r _ => ?_
    simp only [rhoBeta]; ring
  exact intervalIntegrable_sub H.h0 ha hb h0

/-- `B_{q(χ)}(t) = B_{E_D(ψ)}(t)`, by the junction. -/
theorem Bq_chi (t : ℝ) : bval θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) =
    bval θ f t (ED1 θ f ψ) (ED2 θ f ψ) := by
  rw [H.match1, H.match2]

/-- `1 − ρ_β = 1 − F` on `(ψ, χ)` off the breaks. -/
theorem khat_eq {r : ℝ} (hr : r ∈ Ioo ψ (θ - φ)) (hrT : r ∉ S ∪ (fun r => θ - r) '' S) :
    1 - rhoBeta θ f f' r = 1 - Fa θ f r := by
  rw [H.rho3 r hr (H.not_mem_of hrT)]

/-- (10.5): `Γ(t) = B_{q(χ)}(t)` on `[ψ, χ]`. -/
theorem gamma_eq {t : ℝ} (ht : t ∈ Icc ψ (θ - φ)) :
    bval θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) + 1 = gammaClear θ ψ f t := by
  have ht' : t ∈ Icc 0 θ := ⟨by linarith [ht.1, H.hφ, H.hφψ], ht.2.trans H.χθ⟩
  have hψ' : ψ ∈ Icc 0 θ := ⟨by linarith [H.hφ, H.hφψ], H.ψθ⟩
  rw [H.Bq_chi, H.BED_eq ht' hψ', intervalIntegral.integral_symm, gammaClear,
    ← intervalIntegral.integral_neg]
  refine l1062_integral_congr H.hT ht.1 fun r hr hrT => ?_
  rw [H.khat_eq ⟨hr.1, hr.2.trans_le ht.2⟩ hrT, show r - t = -(t - r) by ring, sin_neg]
  ring

theorem contK : Continuous fun x => 1 - Fa θ f x := continuous_const.sub H.contFa

theorem hasDerivAt_gamma (t : ℝ) :
    HasDerivAt (gammaClear θ ψ f) (gammaClearD θ ψ f t) t :=
  l1062_hasDerivAt_sin H.contK ψ t

theorem hasDerivAt_gammaD (t : ℝ) :
    HasDerivAt (gammaClearD θ ψ f) ((1 - Fa θ f t) - gammaClear θ ψ f t) t :=
  l1062_hasDerivAt_cos H.contK ψ t

theorem gamma_chi : gammaClear θ ψ f (θ - φ) = 0 := by
  rw [← H.gamma_eq ⟨H.hψχ.le, le_rfl⟩, bval_Q_self]; ring

/-- Lemma 8.5.2 applied to `Γ` on `[ψ, χ]`. -/
theorem l852 :
    (∀ t ∈ Ioo ψ (θ - φ), 0 < gammaClear θ ψ f t) ∧ 0 < 1 - Fa θ f ψ ∧
      1 - Fa θ f (θ - φ) < 0 ∧ 0 < -gammaClearD θ ψ f (θ - φ) ∧
      -gammaClearD θ ψ f (θ - φ) ≤ -(1 - Fa θ f (θ - φ)) * sin (θ - φ - ψ) := by
  have h := lemma852 (a := ψ) (b := θ - φ) (H := gammaClear θ ψ f) (H' := gammaClearD θ ψ f)
    (f := fun x => 1 - Fa θ f x) (by linarith [H.hψχ]) (by linarith [H.hL, pi_pos])
    (fun x _ => (H.hasDerivAt_gamma x).hasDerivWithinAt)
    (fun x _ => (H.hasDerivAt_gammaD x).hasDerivWithinAt) H.contK.continuousOn
    (fun x hx y hy hxy => by
      have := H.mono ⟨by linarith [hx.1, H.hφψ], hx.2⟩ ⟨by linarith [hy.1, H.hφψ], hy.2⟩ hxy
      simp only; linarith)
    (by simp [gammaClear]) H.gamma_chi
  have h0 : gammaClearD θ ψ f ψ = 0 := by simp [gammaClearD]
  obtain ⟨h1, -⟩ := h.1 h0.ge
  obtain ⟨h2, h3, h4⟩ := h.2 h0
  obtain ⟨h5, h6⟩ := h4 H.hL
  exact ⟨h1, h2, h3, h5, h6⟩

theorem mem_ψ : ψ ∈ Icc 0 θ := ⟨by linarith [H.hφ, H.hφψ], H.ψθ⟩
theorem mem_χ : θ - φ ∈ Icc 0 θ := ⟨H.χpos.le, H.χθ⟩

/-- The junction as a family of moment identities: for `t ∈ [0, θ]`,
`∫_ψ^χ (1 − F(r)) sin(r − t) dr = −s G(χ) sin(χ − t)`. -/
theorem moment_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ∫ r in ψ..θ - φ, (1 - Fa θ f r) * sin (r - t) =
      -(sin θ * Ga θ f (θ - φ) * sin (θ - φ - t)) := by
  have e1 := H.BED_eq ht H.mem_ψ
  have e2 := H.BED_eq ht H.mem_χ
  have e3 := lemma_13_2_5_Bq H.hs.ne' H.hf t (θ - φ)
  have e4 := H.Bq_chi t
  have hsub := intervalIntegral.integral_interval_sub_left (H.intInt t ht H.mem_ψ)
    (H.intInt t ht H.mem_χ)
  have hc : ∫ r in ψ..θ - φ, (1 - Fa θ f r) * sin (r - t) =
      ∫ r in ψ..θ - φ, (1 - rhoBeta θ f f' r) * sin (r - t) :=
    l1062_integral_congr H.hT H.hψχ.le fun r hr hrT => by rw [H.khat_eq hr hrT]
  rw [hc, intervalIntegral.integral_symm]
  linarith

/-- `Γ'(χ) = −s G(χ) = −s F(φ)`. -/
theorem gammaD_chi : gammaClearD θ ψ f (θ - φ) = -(sin θ * Ga θ f (θ - φ)) := by
  have hk := H.contK
  have h0 := H.moment_eq ⟨le_rfl, H.h0.le⟩
  have hχ := H.moment_eq H.mem_χ
  rw [l1062_split_shift hk] at h0 hχ
  rw [gammaClearD, l1062_split_cos hk]
  simp only [sub_zero, sub_self, cos_zero, sin_zero, mul_zero, neg_zero, one_mul,
    zero_mul] at h0 hχ
  have hsχ : 0 < sin (θ - φ) :=
    sin_pos_of_pos_of_lt_pi H.χpos (by linarith [H.hπ, H.hφ])
  set I₁ := ∫ x in ψ..θ - φ, (1 - Fa θ f x) * cos x
  set I₂ := ∫ x in ψ..θ - φ, (1 - Fa θ f x) * sin x
  have e : I₁ * sin (θ - φ) = -(sin θ * Ga θ f (θ - φ)) * cos (θ - φ) * sin (θ - φ) := by
    rw [h0] at hχ; linarith
  have hI₁ : I₁ = -(sin θ * Ga θ f (θ - φ)) * cos (θ - φ) :=
    mul_right_cancel₀ hsχ.ne' e
  have e2 : (sin θ * Ga θ f (θ - φ)) * (sin (θ - φ) ^ 2 + cos (θ - φ) ^ 2) =
      sin θ * Ga θ f (θ - φ) := by rw [sin_sq_add_cos_sq, mul_one]
  rw [hI₁]
  rw [h0]
  linear_combination (-1 : ℝ) * e2

/-- **Lemma 10.6.2, (10.4)**: `F(ψ) < 1 < G(φ)` and `0 < s F(φ) ≤ (G(φ) − 1) sin L`. -/
theorem signs : Fa θ f ψ < 1 ∧ 1 < Ga θ f φ ∧ 0 < sin θ * Fa θ f φ ∧
    sin θ * Fa θ f φ ≤ (Ga θ f φ - 1) * sin (θ - φ - ψ) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := H.l852
  rw [H.gammaD_chi, neg_neg, Ga_eq, sub_sub_cancel] at h4 h5
  rw [Ga_eq]
  refine ⟨by linarith, by linarith, h4, by linarith⟩

/-- The exceptional set: breaks of `f`, of `g`, and `φ`. -/
theorem hT' : (insert φ (S ∪ (fun r => θ - r) '' S)).Countable := H.hT.insert φ

/-- `ρ_β < 1` on the D-tail `(0, ψ)` off the breaks and `φ`. -/
theorem kpos {r : ℝ} (hr : r ∈ Ioo 0 ψ) (hrT : r ∉ insert φ (S ∪ (fun r => θ - r) '' S)) :
    0 < 1 - rhoBeta θ f f' r := by
  have hne : r ≠ φ := fun e => hrT (Or.inl e)
  have hrT2 : r ∉ S ∪ (fun r => θ - r) '' S := fun h => hrT (Or.inr h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [H.rho1 r ⟨hr.1, h⟩ (H.not_mem_of hrT2)]; norm_num
  · rw [H.rho2 r ⟨h, hr.2⟩ (H.not_mem_of hrT2)]
    have h1 : Fa θ f r < Fa θ f ψ :=
      H.mono ⟨h.le, by linarith [hr.2, H.hψχ]⟩ ⟨H.hφψ.le, H.hψχ.le⟩ hr.2
    linarith [H.signs.1]

theorem mem0θ {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ ψ) : x ∈ Icc 0 θ := ⟨h0, h.trans H.ψθ⟩

/-- On `[a, b] ⊆ [0, ψ]` with `t ≤ a`, the tail integral is positive. -/
theorem int_pos {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ψ) (ht0 : 0 ≤ t)
    (ht : t ≤ a) : 0 < ∫ r in a..b, (1 - rhoBeta θ f f' r) * sin (r - t) := by
  refine l1062_integral_pos H.hT' hab (H.intInt t (H.mem0θ ha (hab.le.trans hb))
    (H.mem0θ (ha.trans hab.le) hb)) fun r hr hrT => ?_
  refine mul_pos (H.kpos ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩ hrT)
    (sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) ?_)
  linarith [hr.2, H.ψθ, H.hπ]

/-- On `[a, b] ⊆ [0, ψ]` with `b ≤ t < π`, the tail integral is negative. -/
theorem int_neg {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ψ) (htπ : t < π)
    (ht : b ≤ t) : ∫ r in a..b, (1 - rhoBeta θ f f' r) * sin (r - t) < 0 := by
  have hi := H.intInt t (H.mem0θ ha (hab.le.trans hb)) (H.mem0θ (ha.trans hab.le) hb)
  have := l1062_integral_pos H.hT' hab hi.neg fun r hr hrT => by
    refine neg_pos.2 (mul_neg_of_pos_of_neg (H.kpos ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩ hrT)
      (sin_neg_of_neg_of_neg_pi_lt (by linarith [hr.2]) (by linarith [hr.1])))
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
  linarith

theorem χπ : θ - φ < π := by linarith [H.hπ, H.hφ]

/-- **Lemma 10.6.2 (i)**: for `0 ≤ t ≤ χ` and `0 ≤ x ≤ ψ`, `B_{E_D(x)}(t) ≥ 0`, with equality only
for `x = t` or `(t, x) = (χ, ψ)`. -/
theorem part_i {t x : ℝ} (ht : t ∈ Icc 0 (θ - φ)) (hx : x ∈ Icc 0 ψ) :
    0 ≤ clearanceB θ f t (ED1 θ f x) (ED2 θ f x) ∧
      (clearanceB θ f t (ED1 θ f x) (ED2 θ f x) = 0 → x = t ∨ (t = θ - φ ∧ x = ψ)) := by
  have htθ : t ∈ Icc 0 θ := ⟨ht.1, ht.2.trans H.χθ⟩
  have htπ : t < π := ht.2.trans_lt H.χπ
  rw [clearanceB_eq, H.BED_eq htθ (H.mem0θ hx.1 hx.2)]
  rcases le_or_gt t ψ with htψ | htψ
  · rcases lt_trichotomy t x with h | h | h
    · have := H.int_pos ht.1 h hx.2 ht.1 le_rfl
      exact ⟨this.le, fun e => absurd e this.ne'⟩
    · subst h; simp
    · have := H.int_neg hx.1 h htψ htπ le_rfl
      rw [intervalIntegral.integral_symm]
      exact ⟨by linarith, fun e => by linarith⟩
  · -- split at `ψ`; the first piece is `Γ(t)`
    have hψm := H.mem_ψ
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ψ) (H.intInt t htθ hψm)
      (H.intInt t hψm (H.mem0θ hx.1 hx.2))]
    have hΓ : ∫ r in t..ψ, (1 - rhoBeta θ f f' r) * sin (r - t) = gammaClear θ ψ f t := by
      rw [← H.BED_eq htθ hψm, ← H.Bq_chi, H.gamma_eq ⟨htψ.le, ht.2⟩]
    rw [hΓ]
    have hΓ0 : 0 ≤ gammaClear θ ψ f t ∧ (gammaClear θ ψ f t = 0 → t = θ - φ) := by
      rcases eq_or_lt_of_le ht.2 with e | e
      · subst e; exact ⟨H.gamma_chi.ge, fun _ => rfl⟩
      · have := H.l852.1 t ⟨htψ, e⟩
        exact ⟨this.le, fun h => absurd h this.ne'⟩
    rcases eq_or_lt_of_le hx.2 with e | e
    · subst e; simp only [intervalIntegral.integral_same, add_zero]
      exact ⟨hΓ0.1, fun h => Or.inr ⟨hΓ0.2 h, by simp⟩⟩
    · have := H.int_neg hx.1 e le_rfl htπ htψ.le
      rw [intervalIntegral.integral_symm x ψ]
      exact ⟨by linarith [hΓ0.1], fun h => by linarith [hΓ0.1]⟩

theorem Fa_phi_pos : 0 < Fa θ f φ :=
  lt_of_not_ge fun h => by nlinarith [H.signs.2.2.1, H.hs]

theorem Fa_pos {y : ℝ} (h1 : φ ≤ y) (h2 : y ≤ θ - φ) : 0 < Fa θ f y :=
  H.Fa_phi_pos.trans_le (H.mono.monotoneOn ⟨le_rfl, (H.hφψ.trans H.hψχ).le⟩ ⟨h1, h2⟩ h1)

/-- **Lemma 10.6.2 (ii)**: for `0 ≤ t ≤ χ` and `max(t, φ) ≤ x ≤ χ`, `B_{q(x)}(t) ≥ 0`, with
equality only for `x = t` or `(t, x) = (ψ, χ)`. -/
theorem part_ii {t x : ℝ} (ht : t ∈ Icc 0 (θ - φ)) (hx : x ∈ Icc (max t φ) (θ - φ)) :
    0 ≤ clearanceB θ f t (Q1 θ f x) (Q2 θ f x) ∧
      (clearanceB θ f t (Q1 θ f x) (Q2 θ f x) = 0 → x = t ∨ (t = ψ ∧ x = θ - φ)) := by
  set a := max t φ with ha_def
  have hφχ : φ < θ - φ := H.hφψ.trans H.hψχ
  -- the right endpoint is `E_D(ψ)`
  have hb : 0 ≤ clearanceB θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) ∧
      (clearanceB θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) = 0 → ψ = t ∨ t = θ - φ) := by
    rw [← H.match1, ← H.match2]
    obtain ⟨h1, h2⟩ := H.part_i ht ⟨by linarith [H.hφ, H.hφψ], le_rfl⟩
    exact ⟨h1, fun e => (h2 e).imp id And.left⟩
  -- the left endpoint
  have hself : clearanceB θ f t (Q1 θ f t) (Q2 θ f t) = 0 := by simp [clearanceB]
  have ha : 0 ≤ clearanceB θ f t (Q1 θ f a) (Q2 θ f a) ∧
      (clearanceB θ f t (Q1 θ f a) (Q2 θ f a) = 0 → a = t) := by
    rcases le_or_gt φ t with h | h
    · have : a = t := max_eq_left h
      rw [this, hself]; exact ⟨le_rfl, fun _ => rfl⟩
    · have hφa : a = φ := max_eq_right h.le
      rw [hφa, clearanceB_eq, lemma_13_2_5_Bq H.hs.ne' H.hf, ← clearanceB_eq]
      have h1 := (H.part_i ht ⟨H.hφ.le, H.hφψ.le⟩).1
      have h2 : 0 < sin θ * Ga θ f φ * sin (φ - t) :=
        mul_pos (mul_pos H.hs (by linarith [H.signs.2.1]))
          (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, H.hφ, H.χπ]))
      exact ⟨by linarith, fun e => by linarith⟩
  -- the interior, by Lemma 8.5.1
  have hint : ∀ y ∈ Ioo a (θ - φ), 0 < clearanceB θ f t (Q1 θ f y) (Q2 θ f y) := by
    intro y hy
    have hab : a < θ - φ := hy.1.trans hy.2
    have hφa : φ ≤ a := le_max_right t φ
    have hFpos : ∀ z ∈ Ioo a (θ - φ), 0 < Fa θ f z := fun z hz =>
      H.Fa_pos (hφa.trans hz.1.le) hz.2.le
    have hGpos : ∀ z ∈ Ioo a (θ - φ), 0 < Ga θ f z := fun z hz => by
      rw [Ga_eq]; exact H.Fa_pos (by linarith [hz.2]) (by linarith [hz.1])
    have hFG : MonotoneOn (fun z => Fa θ f z / Ga θ f z) (Ioo a (θ - φ)) := by
      intro z₁ hz₁ z₂ hz₂ hz
      have e1 : Fa θ f z₁ ≤ Fa θ f z₂ := H.mono.monotoneOn
        ⟨hφa.trans hz₁.1.le, hz₁.2.le⟩ ⟨hφa.trans hz₂.1.le, hz₂.2.le⟩ hz
      have e2 : Ga θ f z₂ ≤ Ga θ f z₁ := by
        rw [Ga_eq, Ga_eq]
        exact H.mono.monotoneOn ⟨by linarith [hz₂.2], by linarith [hz₂.1]⟩
          ⟨by linarith [hz₁.2], by linarith [hz₁.1]⟩ (by linarith)
      exact div_le_div₀ (hFpos z₂ hz₂).le e1 (hGpos z₂ hz₂) e2
    have key := lemma851 H.h0 H.hπ ht.1 (le_max_left t φ) hab H.χθ
      (continuous_qPt H.hs.ne' H.hf).continuousOn
      (fun z _ => ⟨1, one_pos, hasDerivAt_qPt H.hs.ne' H.hf z⟩) hFpos hGpos hFG y hy
    rw [clearanceB_eq_inner] at ha hb ⊢
    have hk := le_min (sub_nonneg.1 ha.1) (sub_nonneg.1 hb.1)
    linarith
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e]; exact ⟨ha.1, fun h => Or.inl (ha.2 h)⟩
  rcases eq_or_lt_of_le hx.2 with e' | e'
  · rw [e']
    refine ⟨hb.1, fun h => ?_⟩
    rcases hb.2 h with h | h
    · exact Or.inr ⟨h.symm, rfl⟩
    · exact Or.inl h.symm
  · have := hint x ⟨e, e'⟩
    exact ⟨this.le, fun h => absurd h this.ne'⟩

end Hyp1062

/-- **Lemma 10.6.2 (Clearance on the core and the adjacent tail)**, for `0 < θ < π` and either
five-phase pattern. Conclusions: (10.4); `Γ = B_{q(χ)} > 0` on `(ψ, χ)` with
`Γ(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx`; parts (i) and (ii) with their equality cases. -/
theorem lemma1062 {θ φ ψ : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (H : Hyp1062 θ φ ψ f f' S) :
    (Fa θ f ψ < 1 ∧ 1 < Ga θ f φ ∧ 0 < sin θ * Fa θ f φ ∧
      sin θ * Fa θ f φ ≤ (Ga θ f φ - 1) * sin (θ - φ - ψ)) ∧
    (∀ t ∈ Icc ψ (θ - φ),
      clearanceB θ f t (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) = gammaClear θ ψ f t) ∧
    (∀ t ∈ Ioo ψ (θ - φ), 0 < gammaClear θ ψ f t) ∧
    (∀ t ∈ Icc 0 (θ - φ), ∀ x ∈ Icc 0 ψ,
      0 ≤ clearanceB θ f t (ED1 θ f x) (ED2 θ f x) ∧
      (clearanceB θ f t (ED1 θ f x) (ED2 θ f x) = 0 → x = t ∨ (t = θ - φ ∧ x = ψ))) ∧
    (∀ t ∈ Icc 0 (θ - φ), ∀ x ∈ Icc (max t φ) (θ - φ),
      0 ≤ clearanceB θ f t (Q1 θ f x) (Q2 θ f x) ∧
      (clearanceB θ f t (Q1 θ f x) (Q2 θ f x) = 0 → x = t ∨ (t = ψ ∧ x = θ - φ))) :=
  ⟨H.signs, fun t ht => by rw [clearanceB_eq]; exact H.gamma_eq ht, H.l852.1,
    fun _ ht _ hx => H.part_i ht hx, fun _ ht _ hx => H.part_ii ht hx⟩

end AngledSofa.Paper
