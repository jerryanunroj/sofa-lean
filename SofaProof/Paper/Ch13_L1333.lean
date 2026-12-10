import SofaProof.Paper.Ch13_L1332

/-!
# Lemma 13.3.3 (The cap) for a general balanced datum

Let `(f; φ, ψ)` be a balanced datum (Definition 13.3.1, `Ch13.BalancedDatum`) with `ρ_β ≥ 0` and
`ℓ > 0`. Lemma 13.3.3: the closed curve
`[c_α(θ), c_β(0)] ∪ c_β([0, θ]) ∪ [c_β(θ), c_α(0)] ∪ c_α([0, θ])`
bounds a compact convex set `K ⊂ P` with
`K ⊂ {p : (p - y(t)) · u_α(t) ≤ 0, (p - y(t)) · u_β(t) ≤ 0}` for `0 ≤ t ≤ θ`,
`K ∩ {p₂ = 0} = [c_β(θ), c_α(0)]` and `[x₀ - ℓ, x₀ + ℓ] × [0, 1] ⊂ K`.

Here `K` is `FiveSofa.cap θ f`, the set of points of the strip `P = {0 ≤ p₂ ≤ 1}` that lie in
every outer half-plane; `aval θ f t x y` and `bval θ f t x y` are the two signed distances
`(p - y(t)) · u_α(t)` and `(p - y(t)) · u_β(t)` for `p = (x, y)`. "The curve bounds `K`" is
stated as `frontier K = capCurve θ f`, where `capCurve` is the closed curve above.

The proof needs only `ℓ ≥ 0`, so the theorem is stated under that weaker hypothesis. The paper's
argument (the tangent angle of the curve is nondecreasing) is carried out through the support
inequalities: `c_β(s)` lies in the `β`-half-plane at `t` because
`(c_β(s) - c_β(t)) · u_β(t) = ∫_t^s ρ_β sin (t - r) dr ≤ 0`, and along `c_α` the same quantity
first decreases and then increases, so it is at most its values at the two corners.

The density hypothesis `ρ_β ≥ 0` is imposed on the table `ObtuseMono.rhoB` of the datum, on the
open interval `(0, θ)`. As in `Ch13_L1332.lean`, `ρ_β` itself (`rhoBeta`) agrees with the table
off the countable set of breaks.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set MeasureTheory FiveSofa ObtuseMono Filter Topology

/-- The point `(x, y)` of the plane. -/
def capPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] theorem capPt_zero (x y : ℝ) : capPt x y 0 = x := rfl
@[simp] theorem capPt_one (x y : ℝ) : capPt x y 1 = y := rfl

/-- The closed curve of Lemma 13.3.3:
`[c_α(θ), c_β(0)] ∪ c_β([0, θ]) ∪ [c_β(θ), c_α(0)] ∪ c_α([0, θ])`. -/
def capCurve (θ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (capPt (Ca1 θ f θ) (Ca2 θ f θ)) (capPt (Cb1 θ f 0) (Cb2 θ f 0)) ∪
    (fun t => capPt (Cb1 θ f t) (Cb2 θ f t)) '' Icc 0 θ ∪
    segment ℝ (capPt (Cb1 θ f θ) (Cb2 θ f θ)) (capPt (Ca1 θ f 0) (Ca2 θ f 0)) ∪
    (fun t => capPt (Ca1 θ f t) (Ca2 θ f t)) '' Icc 0 θ

theorem ext_capPt (p : EuclideanSpace ℝ (Fin 2)) : p = capPt (p 0) (p 1) := by
  ext i; fin_cases i <;> rfl

/-- A horizontal segment. -/
theorem mem_segment_capPt_iff {a b c : ℝ} (hab : a ≤ b) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ segment ℝ (capPt a c) (capPt b c) ↔ p 1 = c ∧ p 0 ∈ Icc a b := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, capPt_zero, capPt_one]
    obtain rfl : u = 1 - v := by linarith
    refine ⟨by ring, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hv (sub_nonneg.2 hab), mul_nonneg hu (sub_nonneg.2 hab)]
  · rintro ⟨h1, h0a, h0b⟩
    rcases eq_or_lt_of_le hab with e | hlt
    · subst e
      have : p = capPt a c := by rw [ext_capPt p, h1, le_antisymm h0b h0a]
      rw [this]
      exact left_mem_segment ℝ _ _
    · refine ⟨(b - p 0) / (b - a), (p 0 - a) / (b - a), div_nonneg (by linarith)
        (by linarith), div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
      have hne : b - a ≠ 0 := by linarith
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, capPt_zero]
        field_simp; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, capPt_one, h1]
        field_simp; ring

theorem integral_nonpos_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ r ∈ Icc a b, g r ≤ 0) :
    ∫ r in a..b, g r ≤ 0 := by
  have := intervalIntegral.integral_nonneg (μ := volume) hab fun r hr => neg_nonneg.2 (hg r hr)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- An interior point can be pushed a little in any direction. -/
theorem exists_add_smul_mem {K : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ interior K) (n : EuclideanSpace ℝ (Fin 2)) : ∃ δ : ℝ, 0 < δ ∧ p + δ • n ∈ K := by
  have hc : Continuous fun δ : ℝ => p + δ • n := by fun_prop
  have hK : K ∈ 𝓝 (p + (0 : ℝ) • n) := by
    rw [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.1 hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hK)
  refine ⟨ε / 2, by positivity, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

namespace BalancedDatum

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {S : Set ℝ} (D : BalancedDatum θ f f' φ ψ S)
include D

set_option linter.unusedSectionVars false

theorem hasDerivAt_Cb2 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S)) :
    HasDerivAt (Cb2 θ f) (rhoBeta θ f f' r * -sin r) r := by
  obtain ⟨hfa, hgb⟩ := hasDerivAt_pair D.hd hr
  exact (lemma_13_2_4_a D.hs D.hf hfa hgb).2.2.2

theorem rhoB_nonneg_Icc (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    0 ≤ rhoB θ φ ψ f t := by
  rcases eq_or_lt_of_le ht.1 with e | h0
  · rw [← e, D.rhoB_I D.hφ]; norm_num
  rcases eq_or_lt_of_le ht.2 with e | h1
  · rw [e, D.rhoB_V (by linarith [D.hφ])]
  exact hρ t ⟨h0, h1⟩

/-- The displacement of `c_β` along a fixed direction: for `0 ≤ a ≤ b ≤ θ`,
`(c_β(b) - c_β(a)) · (A, B) = ∫_a^b ρ_β (-A cos r - B sin r) dr`. -/
theorem Cb_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) (A B : ℝ) :
    (Cb1 θ f b - Cb1 θ f a) * A + (Cb2 θ f b - Cb2 θ f a) * B =
      ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * A - sin r * B) := by
  have hw : Continuous fun r => -cos r * A - sin r * B := by fun_prop
  have hint : IntervalIntegrable (fun r => rhoBeta θ f f' r * (-cos r * A - sin r * B))
      volume a b :=
    (D.intervalIntegrable_rhoBeta_mul hw).mono_set (by
      rw [uIcc_of_le D.hθ.le, uIcc_of_le hab]; exact Icc_subset_Icc ha hb)
  have h := integral_eq_sub_off (F := fun r => Cb1 θ f r * A + Cb2 θ f r * B)
    (F' := fun r => rhoBeta θ f f' r * (-cos r * A - sin r * B))
    D.breaks_countable hab
    (((continuous_Cb1 D.hf).mul continuous_const).add
      ((continuous_Cb2 D.hf).mul continuous_const)).continuousOn
    (fun x hx hB => by
      have hx' : x ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S) :=
        ⟨⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩, hB⟩
      exact (((D.hasDerivAt_Cb1 hx').mul_const A).add ((D.hasDerivAt_Cb2 hx').mul_const B)).congr_deriv
        (by ring))
    hint
  have e : ∫ r in a..b, rhoBeta θ f f' r * (-cos r * A - sin r * B) =
      ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * A - sin r * B) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (D.breaks_countable.measure_zero volume),
      ae_ne_real θ] with x hxB hxθ hx
    rw [D.hrho x ⟨⟨ha.trans_lt hx.1, lt_of_le_of_ne (hx.2.trans hb) hxθ⟩, hxB⟩]
  rw [← e, h]
  ring

/-- `c_β(s)` lies in every outer `β`-half-plane. -/
theorem cap_bval_Cb_le (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t) {s t : ℝ} (hs : s ∈ Icc 0 θ)
    (ht : t ∈ Icc 0 θ) : bval θ f t (Cb1 θ f s) (Cb2 θ f s) ≤ 0 := by
  rw [bval_sub θ f t _ _ (Cb1 θ f t) (Cb2 θ f t), bval_Cb_self, zero_sub]
  rcases le_total t s with hts | hst
  · have h := D.Cb_diff ht.1 hts hs.2 (-sin t) (cos t)
    have hle : ∫ r in t..s, rhoB θ φ ψ f r * (-cos r * -sin t - sin r * cos t) ≤ 0 := by
      refine integral_nonpos_Icc hts fun r hr => ?_
      have hrm : r ∈ Icc 0 θ := ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
      have e : -cos r * -sin t - sin r * cos t = sin (t - r) := by rw [sin_sub]; ring
      rw [e]
      have : sin (t - r) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1])
        (by linarith [hrm.2, ht.1, D.hθπ])
      exact mul_nonpos_of_nonneg_of_nonpos (D.rhoB_nonneg_Icc hρ hrm) this
    linarith
  · have h := D.Cb_diff hs.1 hst ht.2 (-sin t) (cos t)
    have hle : 0 ≤ ∫ r in s..t, rhoB θ φ ψ f r * (-cos r * -sin t - sin r * cos t) := by
      refine intervalIntegral.integral_nonneg hst fun r hr => ?_
      have hrm : r ∈ Icc 0 θ := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      have e : -cos r * -sin t - sin r * cos t = sin (t - r) := by rw [sin_sub]; ring
      rw [e]
      have : 0 ≤ sin (t - r) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2])
        (by linarith [hrm.1, ht.2, D.hθπ])
      exact mul_nonneg (D.rhoB_nonneg_Icc hρ hrm) this
    linarith

theorem Mid_eq : Mid θ f = 2 * Q1 θ f (θ / 2) := (lemma_13_2_4_e D.hs D.hf).1

theorem Ca1_eq (t : ℝ) : Ca1 θ f t = Mid θ f - Cb1 θ f (θ - t) := by
  simp only [Cb1_eq D.hf, sub_sub_cancel]

theorem Ca2_eq (t : ℝ) : Ca2 θ f t = Cb2 θ f (θ - t) := by
  rw [Cb2_eq D.hf, sub_sub_cancel]

/-- `c_α(s)` lies in every outer `β`-half-plane. -/
theorem cap_bval_Ca_le (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) {s t : ℝ} (hs : s ∈ Icc 0 θ)
    (ht : t ∈ Icc 0 θ) : bval θ f t (Ca1 θ f s) (Ca2 θ f s) ≤ 0 := by
  obtain ⟨-, ⟨hb0, hb0'⟩, ⟨ha0, ha0'⟩, ⟨hbθ, hbθ'⟩, ⟨haθ, haθ'⟩, -⟩ := D.lemma_13_3_2
  set ℓ := ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t
  have hst : sin t ≥ 0 := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans D.hθπ.le)
  set σ := θ - s with hσ
  have hσm : σ ∈ Icc 0 θ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [D.Ca1_eq, D.Ca2_eq]
  -- `h σ = bval t (M - c_β₁(σ)) (c_β₂(σ))`
  have hdiff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ →
      bval θ f t (Mid θ f - Cb1 θ f b) (Cb2 θ f b) -
          bval θ f t (Mid θ f - Cb1 θ f a) (Cb2 θ f a) =
        ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * sin t - sin r * cos t) := by
    intro a b ha hab hb
    rw [← D.Cb_diff ha hab hb, bval_sub θ f t _ _ (Mid θ f - Cb1 θ f a) (Cb2 θ f a)]
    ring
  have hsin : ∀ r, -cos r * sin t - sin r * cos t = -sin (r + t) := fun r => by
    rw [sin_add]; ring
  -- the two corners
  have hM : Mid θ f = 2 * Q1 θ f (θ / 2) := D.Mid_eq
  have h0 : bval θ f t (Mid θ f - Cb1 θ f 0) (Cb2 θ f 0) ≤ 0 := by
    have := D.cap_bval_Cb_le hρ ⟨le_rfl, D.hθ.le⟩ ht
    rw [bval_sub θ f t _ _ (Cb1 θ f 0) (Cb2 θ f 0)]
    have e : Mid θ f - Cb1 θ f 0 - Cb1 θ f 0 = 2 * ℓ := by rw [hM, hb0]; ring
    rw [e]
    nlinarith
  have hθ' : bval θ f t (Mid θ f - Cb1 θ f θ) (Cb2 θ f θ) ≤ 0 := by
    have := D.cap_bval_Cb_le hρ ⟨D.hθ.le, le_rfl⟩ ht
    rw [bval_sub θ f t _ _ (Cb1 θ f θ) (Cb2 θ f θ)]
    have e : Mid θ f - Cb1 θ f θ - Cb1 θ f θ = 4 * ℓ := by rw [hM, hbθ]; ring
    rw [e]
    nlinarith
  rcases le_total σ (π - t) with h1 | h1
  · have h := hdiff 0 σ le_rfl hσm.1 hσm.2
    have hle : ∫ r in (0 : ℝ)..σ, rhoB θ φ ψ f r * (-cos r * sin t - sin r * cos t) ≤ 0 := by
      refine integral_nonpos_Icc hσm.1 fun r hr => ?_
      have hrm : r ∈ Icc 0 θ := ⟨hr.1, hr.2.trans hσm.2⟩
      rw [hsin]
      have : 0 ≤ sin (r + t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1, ht.1])
        (by linarith [hr.2])
      nlinarith [D.rhoB_nonneg_Icc hρ hrm]
    linarith
  · have h := hdiff σ θ hσm.1 hσm.2 le_rfl
    have hle : 0 ≤ ∫ r in σ..θ, rhoB θ φ ψ f r * (-cos r * sin t - sin r * cos t) := by
      refine intervalIntegral.integral_nonneg hσm.2 fun r hr => ?_
      have hrm : r ∈ Icc 0 θ := ⟨hσm.1.trans hr.1, hr.2⟩
      rw [hsin]
      have : sin (r + t) ≤ 0 := by
        have e : sin (r + t) = -sin (r + t - π) := by rw [sin_sub_pi]; ring
        rw [e, neg_nonpos]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
          (by linarith [hr.2, ht.2, D.hθπ])
      nlinarith [D.rhoB_nonneg_Icc hρ hrm]
    linarith

/-- The cap is symmetric about the axis `x = M/2`. -/
theorem cap_reflect {x y : ℝ} (h : InCap θ f x y) : InCap θ f (Mid θ f - x) y := by
  obtain ⟨h0, h1, hw⟩ := h
  refine ⟨h0, h1, fun t ht => ?_⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_⟩
  · rw [aval_eq_bval D.hf, sub_sub_cancel]; exact (hw _ ht').2
  · rw [bval_eq_aval D.hf, sub_sub_cancel]; exact (hw _ ht').1

theorem Cb2_mem (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t) {s : ℝ} (hs : s ∈ Icc 0 θ) :
    0 ≤ Cb2 θ f s ∧ Cb2 θ f s ≤ 1 := by
  obtain ⟨-, ⟨-, hb0'⟩, -, ⟨-, hbθ'⟩, -⟩ := D.lemma_13_3_2
  have key : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → Cb2 θ f b ≤ Cb2 θ f a := by
    intro a b ha hab hb
    have h := D.Cb_diff ha hab hb 0 1
    have hle : ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * 0 - sin r * 1) ≤ 0 := by
      refine integral_nonpos_Icc hab fun r hr => ?_
      have hrm : r ∈ Icc 0 θ := ⟨ha.trans hr.1, hr.2.trans hb⟩
      have : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hrm.1 (hrm.2.trans D.hθπ.le)
      nlinarith [D.rhoB_nonneg_Icc hρ hrm]
    linarith
  exact ⟨hbθ' ▸ key s θ hs.1 hs.2 le_rfl, hb0' ▸ key 0 s le_rfl hs.1 hs.2⟩

theorem inCap_Cb (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) {s : ℝ} (hs : s ∈ Icc 0 θ) :
    InCap θ f (Cb1 θ f s) (Cb2 θ f s) := by
  obtain ⟨h0, h1⟩ := D.Cb2_mem hρ hs
  refine ⟨h0, h1, fun t ht => ⟨?_, D.cap_bval_Cb_le hρ hs ht⟩⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs' : θ - s ∈ Icc 0 θ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h := D.cap_bval_Ca_le hρ hℓ hs' ht'
  rw [D.Ca1_eq, D.Ca2_eq, sub_sub_cancel] at h
  rw [aval_eq_bval D.hf]
  exact h

theorem inCap_Ca (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) {s : ℝ} (hs : s ∈ Icc 0 θ) :
    InCap θ f (Ca1 θ f s) (Ca2 θ f s) := by
  have hs' : θ - s ∈ Icc 0 θ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [D.Ca1_eq, D.Ca2_eq]
  exact D.cap_reflect (D.inCap_Cb hρ hℓ hs')

/-- The top edge `[c_α(θ), c_β(0)]` is `{1} × [x₀ - ℓ, x₀ + ℓ]`. -/
theorem topEdge_eq (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) :
    segment ℝ (capPt (Ca1 θ f θ) (Ca2 θ f θ)) (capPt (Cb1 θ f 0) (Cb2 θ f 0)) =
      {p | p 1 = 1 ∧ p 0 ∈ Icc (Cb1 θ f 0) (Ca1 θ f θ)} := by
  obtain ⟨-, ⟨hb0, hb0'⟩, ⟨ha0, ha0'⟩, -⟩ := D.lemma_13_3_2
  rw [segment_symm, hb0', ha0']
  ext p
  rw [mem_segment_capPt_iff (by rw [hb0, ha0]; linarith)]
  rfl

/-- The bottom edge `[c_β(θ), c_α(0)]` is `{0} × [x₀ - 2ℓ, x₀ + 2ℓ]`. -/
theorem botEdge_eq (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) :
    segment ℝ (capPt (Cb1 θ f θ) (Cb2 θ f θ)) (capPt (Ca1 θ f 0) (Ca2 θ f 0)) =
      {p | p 1 = 0 ∧ p 0 ∈ Icc (Cb1 θ f θ) (Ca1 θ f 0)} := by
  obtain ⟨-, -, -, ⟨hbθ, hbθ'⟩, ⟨haθ, haθ'⟩, -⟩ := D.lemma_13_3_2
  rw [hbθ', haθ']
  ext p
  rw [mem_segment_capPt_iff (by rw [hbθ, haθ]; linarith)]
  rfl

theorem capCurve_subset (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) : capCurve θ f ⊆ cap θ f := by
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, D.hθ.le⟩
  have mθ : θ ∈ Icc 0 θ := ⟨D.hθ.le, le_rfl⟩
  have hseg : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a ∈ cap θ f → b ∈ cap θ f →
      segment ℝ a b ⊆ cap θ f := fun ha hb => (convex_cap θ f).segment_subset ha hb
  rintro p (((hp | ⟨s, hs, rfl⟩) | hp) | ⟨s, hs, rfl⟩)
  · exact hseg (D.inCap_Ca hρ hℓ mθ) (D.inCap_Cb hρ hℓ m0) hp
  · exact D.inCap_Cb hρ hℓ hs
  · exact hseg (D.inCap_Cb hρ hℓ mθ) (D.inCap_Ca hρ hℓ m0) hp
  · exact D.inCap_Ca hρ hℓ hs

/-- On the first phase the contact point moves on a circle of radius `1/2`:
`c_β(t) = c_β(0) + ½ (-sin t, cos t - 1)` for `0 ≤ t ≤ φ`. -/
theorem Cb_phaseI {t : ℝ} (ht : t ∈ Icc 0 φ) :
    Cb1 θ f t = Cb1 θ f 0 - sin t / 2 ∧ Cb2 θ f t = Cb2 θ f 0 - (1 - cos t) / 2 := by
  have htθ : t ≤ θ := ht.2.trans (by linarith [D.hφθ, D.hφ])
  have hI : ∀ A B : ℝ, ∫ r in (0 : ℝ)..t, rhoB θ φ ψ f r * (-cos r * A - sin r * B) =
      ∫ r in (0 : ℝ)..t, 1 / 2 * (-cos r * A - sin r * B) :=
    fun A B => integral_congr_Ioo ht.1 fun r hr => by rw [D.rhoB_I (hr.2.trans_le ht.2)]
  have h1 := D.Cb_diff le_rfl ht.1 htθ 1 0
  have h2 := D.Cb_diff le_rfl ht.1 htθ 0 1
  rw [hI] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg, integral_cos, integral_sin, sin_zero, cos_zero] at h1 h2
  constructor <;> linarith

/-- The top slice of the cap: `InCap x 1 → c_β(0)₁ ≤ x`. -/
theorem top_left {x : ℝ} (h : InCap θ f x 1) : Cb1 θ f 0 ≤ x := by
  obtain ⟨-, ⟨hb0, hb0'⟩, -⟩ := D.lemma_13_3_2
  by_contra hx
  replace hx := not_le.1 hx
  set d := Cb1 θ f 0 - x with hd
  have hd0 : 0 < d := by linarith
  set t := min φ d with htdef
  have ht0 : 0 < t := lt_min D.hφ hd0
  have htφ : t ≤ φ := min_le_left _ _
  have htd : t ≤ d := min_le_right _ _
  have hφ2 : φ < π / 2 := by linarith [D.hφθ, D.hθπ]
  have htθ : t ∈ Icc 0 θ := ⟨ht0.le, htφ.trans (by linarith [D.hφθ, D.hφ])⟩
  obtain ⟨e1, e2⟩ := D.Cb_phaseI ⟨ht0.le, htφ⟩
  have hb := (h.2.2 t htθ).2
  rw [bval_sub θ f t _ _ (Cb1 θ f t) (Cb2 θ f t), bval_Cb_self, e1, e2, hb0'] at hb
  have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hsin' : sin t ≤ t := sin_le ht0.le
  have hcos : 0 ≤ cos t := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos' : cos t ≤ 1 := cos_le_one t
  nlinarith [mul_nonneg (sub_nonneg.2 hcos') hcos, mul_pos hsin hd0]

/-- The floor slice of the cap: `InCap x 0 → c_β(θ)₁ ≤ x`. -/
theorem bot_left {x : ℝ} (h : InCap θ f x 0) : Cb1 θ f θ ≤ x := by
  obtain ⟨-, -, -, ⟨hbθ, hbθ'⟩, -⟩ := D.lemma_13_3_2
  have hb := (h.2.2 θ ⟨D.hθ.le, le_rfl⟩).2
  rw [bval_sub θ f θ _ _ (Cb1 θ f θ) (Cb2 θ f θ), bval_Cb_self, hbθ'] at hb
  have hs := sin_pos_of_pos_of_lt_pi D.hθ D.hθπ
  nlinarith

/-- An interior slice of the cap: for `0 < y < 1` there is `t ∈ (0, θ)` with `c_β(t)₂ = y`, and
`InCap x y` gives `c_β(t)₁ ≤ x ≤ M - c_β(t)₁ = c_α(θ - t)₁`. -/
theorem mid_slice (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ∃ t ∈ Ioo 0 θ, Cb2 θ f t = y ∧ ∀ x, InCap θ f x y →
      Cb1 θ f t ≤ x ∧ x ≤ Mid θ f - Cb1 θ f t := by
  obtain ⟨-, ⟨-, hb0'⟩, -, ⟨-, hbθ'⟩, -⟩ := D.lemma_13_3_2
  have hiv := intermediate_value_Icc' D.hθ.le (continuous_Cb2 (θ := θ) D.hf).continuousOn
  rw [hb0', hbθ'] at hiv
  obtain ⟨t, ht, hty⟩ := hiv ⟨hy.1.le, hy.2.le⟩
  have ht0 : t ≠ 0 := by rintro rfl; rw [hb0'] at hty; linarith [hy.2]
  have htθ : t ≠ θ := by rintro rfl; rw [hbθ'] at hty; linarith [hy.1]
  have ht' : t ∈ Ioo 0 θ := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htθ⟩
  have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht'.1 (ht'.2.trans D.hθπ)
  have key : ∀ x, InCap θ f x y → Cb1 θ f t ≤ x := fun x hx => by
    have hb := (hx.2.2 t ht).2
    rw [bval_sub θ f t _ _ (Cb1 θ f t) (Cb2 θ f t), bval_Cb_self, hty] at hb
    nlinarith
  refine ⟨t, ht', hty, fun x hx => ⟨key x hx, ?_⟩⟩
  have := key _ (D.cap_reflect hx)
  linarith

/-- A point strictly between two points of a horizontal slice `0 < y < 1` is interior. -/
theorem mem_interior_cap {a b x y : ℝ} (hy : y ∈ Ioo 0 1) (hax : a < x) (hxb : x < b)
    (ha : InCap θ f a y) (hb : InCap θ f b y) : capPt x y ∈ interior (cap θ f) := by
  have hstrict : ∀ t ∈ Icc 0 θ, aval θ f t x y < 0 ∧ bval θ f t x y < 0 := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.2 with e | hlt
      · subst e
        simp only [aval, sub_self, sin_zero, mul_zero, cos_zero, mul_one, zero_add,
          Y2_self D.hf]
        linarith [hy.2]
      · have hs : 0 < sin (θ - t) :=
          sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, D.hθπ])
        rw [aval_sub θ f t x y b y]
        have := (hb.2.2 t ht).1
        nlinarith
    · rcases eq_or_lt_of_le ht.1 with e | hlt
      · subst e
        simp only [bval, sin_zero, mul_zero, neg_zero, cos_zero, mul_one, zero_add, Y2_zero]
        linarith [hy.2]
      · have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi hlt (ht.2.trans_lt D.hθπ)
        rw [bval_sub θ f t x y a y]
        have := (ha.2.2 t ht).2
        nlinarith
  rw [mem_interior_iff_mem_nhds]
  set p := capPt x y
  have hY1 := continuous_Y1 (θ := θ) D.hf
  have hY2 := continuous_Y2 (θ := θ) D.hf
  have hev : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 θ, aval θ f t (q 0) (q 1) < 0 ∧
      bval θ f t (q 0) (q 1) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have ca : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => aval θ f z.2 (z.1 0) (z.1 1) := by
      unfold aval; fun_prop
    have cb : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => bval θ f z.2 (z.1 0) (z.1 1) := by
      unfold bval; fun_prop
    exact (ca.continuousAt.eventually_lt continuousAt_const (hstrict t ht).1).and
      (cb.continuousAt.eventually_lt continuousAt_const (hstrict t ht).2)
  have c1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1 := by fun_prop
  have h0 : ∀ᶠ q in 𝓝 p, 0 < q 1 :=
    continuousAt_const.eventually_lt c1.continuousAt (by simpa [p] using hy.1)
  have h1 : ∀ᶠ q in 𝓝 p, q 1 < 1 :=
    c1.continuousAt.eventually_lt continuousAt_const (by simpa [p] using hy.2)
  filter_upwards [hev, h0, h1] with q hq hq0 hq1
  exact ⟨hq0.le, hq1.le, fun t ht => ⟨(hq t ht).1.le, (hq t ht).2.le⟩⟩


theorem mem_cap_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ cap θ f ↔ InCap θ f (p 0) (p 1) :=
  Iff.rfl

theorem isCompact_cap : IsCompact (cap θ f) := by
  have hs := sin_pos_of_pos_of_lt_pi D.hθ D.hθπ
  set lo := Y1 θ f θ - 1 / sin θ
  set hi := Y1 θ f 0 + 1 / sin θ
  set box : Fin 2 → Set ℝ := ![Icc lo hi, Icc 0 1]
  have hbox : IsCompact (Set.pi univ box) :=
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  refine (hbox.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).of_isClosed_subset
    (isClosed_cap θ f) fun p hp => ?_
  obtain ⟨hy0, hy1, hw⟩ := hp
  refine ⟨EuclideanSpace.equiv (Fin 2) ℝ p, fun i _ => ?_, by simp⟩
  have hb := (hw θ ⟨D.hθ.le, le_rfl⟩).2
  have ha := (hw 0 ⟨le_rfl, D.hθ.le⟩).1
  simp only [bval, aval, Y2_self D.hf, Y2_zero, sub_zero] at hb ha
  have hc1 := cos_le_one θ
  have hc2 := neg_one_le_cos θ
  have e1 : (p 1 - 1) * cos θ ≥ -1 := by nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith :
    (0 : ℝ) ≤ 1 - cos θ)]
  have e2 : (p 1 - 1) * cos θ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith :
    (0 : ℝ) ≤ 1 + cos θ)]
  fin_cases i
  · show p 0 ∈ Icc lo hi
    constructor
    · show Y1 θ f θ - 1 / sin θ ≤ p 0
      have : -1 / sin θ ≤ p 0 - Y1 θ f θ := by rw [div_le_iff₀ hs]; nlinarith
      rw [neg_div] at this; linarith
    · show p 0 ≤ Y1 θ f 0 + 1 / sin θ
      have : p 0 - Y1 θ f 0 ≤ 1 / sin θ := by rw [le_div_iff₀ hs]; nlinarith
      linarith
  · exact ⟨hy0, hy1⟩

/-- `frontier K ⊆` the closed curve. -/
theorem frontier_cap_subset (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) :
    frontier (cap θ f) ⊆ capCurve θ f := by
  intro p hp
  have hpK : p ∈ cap θ f := (isClosed_cap θ f).frontier_subset hp
  have hpi : p ∉ interior (cap θ f) := hp.2
  have hy0 : 0 ≤ p 1 := hpK.1
  have hy1 : p 1 ≤ 1 := hpK.2.1
  rcases eq_or_lt_of_le hy0 with e | hy0'
  · refine Or.inl (Or.inr ?_)
    rw [D.botEdge_eq hℓ]
    have h1 : InCap θ f (p 0) 0 := e ▸ hpK
    have l := D.bot_left h1
    have r := D.bot_left (D.cap_reflect h1)
    have hc : Ca1 θ f 0 = Mid θ f - Cb1 θ f θ := by rw [D.Ca1_eq, sub_zero]
    exact ⟨e.symm, l, by rw [hc]; linarith⟩
  rcases eq_or_lt_of_le hy1 with e | hy1'
  · refine Or.inl (Or.inl (Or.inl ?_))
    rw [D.topEdge_eq hℓ]
    have h1 : InCap θ f (p 0) 1 := e ▸ hpK
    have l := D.top_left h1
    have r := D.top_left (D.cap_reflect h1)
    have hc : Ca1 θ f θ = Mid θ f - Cb1 θ f 0 := by rw [D.Ca1_eq, sub_self]
    exact ⟨e, l, by rw [hc]; linarith⟩
  obtain ⟨t, ht, hty, hx⟩ := D.mid_slice hρ ⟨hy0', hy1'⟩
  obtain ⟨hl, hr⟩ := hx _ hpK
  have htm : t ∈ Icc 0 θ := ⟨ht.1.le, ht.2.le⟩
  have htm' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases eq_or_lt_of_le hl with e | hl'
  · refine Or.inl (Or.inl (Or.inr ⟨t, htm, ?_⟩))
    show capPt (Cb1 θ f t) (Cb2 θ f t) = p
    rw [ext_capPt p, ← e, hty]
  rcases eq_or_lt_of_le hr with e | hr'
  · refine Or.inr ⟨θ - t, htm', ?_⟩
    show capPt (Ca1 θ f (θ - t)) (Ca2 θ f (θ - t)) = p
    rw [ext_capPt p, e, ← hty, D.Ca1_eq, D.Ca2_eq, sub_sub_cancel]
  exfalso
  apply hpi
  have ha : InCap θ f (Cb1 θ f t) (p 1) := hty ▸ D.inCap_Cb hρ hℓ htm
  have hb : InCap θ f (Mid θ f - Cb1 θ f t) (p 1) := by
    have := D.inCap_Ca hρ hℓ htm'
    rwa [D.Ca1_eq, D.Ca2_eq, sub_sub_cancel, hty] at this
  rw [ext_capPt p]
  exact D.mem_interior_cap ⟨hy0', hy1'⟩ hl' hr' ha hb

/-- The closed curve `⊆ frontier K`. -/
theorem capCurve_subset_frontier (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) :
    capCurve θ f ⊆ frontier (cap θ f) := by
  intro p hp
  refine ⟨subset_closure (D.capCurve_subset hρ hℓ hp), fun hpi => ?_⟩
  have coord : ∀ (δ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (p + δ • n) i = p i + δ * n i := fun δ n i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hp with ((hp | ⟨s, hs, rfl⟩) | hp) | ⟨s, hs, rfl⟩
  · rw [D.topEdge_eq hℓ] at hp
    obtain ⟨δ, hδ, hq⟩ := exists_add_smul_mem hpi (capPt 0 1)
    have := hq.2.1
    rw [coord, hp.1, capPt_one] at this
    linarith
  · obtain ⟨δ, hδ, hq⟩ := exists_add_smul_mem hpi (capPt (-sin s) (cos s))
    have hb := (hq.2.2 s hs).2
    rw [coord, coord, bval_sub θ f s _ _ (Cb1 θ f s) (Cb2 θ f s), bval_Cb_self] at hb
    simp only [capPt_zero, capPt_one] at hb
    nlinarith [sin_sq_add_cos_sq s]
  · rw [D.botEdge_eq hℓ] at hp
    obtain ⟨δ, hδ, hq⟩ := exists_add_smul_mem hpi (capPt 0 (-1))
    have := hq.1
    rw [coord, hp.1, capPt_one] at this
    linarith
  · obtain ⟨δ, hδ, hq⟩ := exists_add_smul_mem hpi (capPt (sin (θ - s)) (cos (θ - s)))
    have ha := (hq.2.2 s hs).1
    rw [coord, coord, aval_sub θ f s _ _ (Ca1 θ f s) (Ca2 θ f s), aval_Ca_self] at ha
    simp only [capPt_zero, capPt_one] at ha
    nlinarith [sin_sq_add_cos_sq (θ - s)]

/-- **Lemma 13.3.3 (The cap).** Let `(f; φ, ψ)` be a balanced datum with `ρ_β ≥ 0` and
`ℓ ≥ 0` (the paper assumes `ℓ > 0`). Then the closed curve
`[c_α(θ), c_β(0)] ∪ c_β([0, θ]) ∪ [c_β(θ), c_α(0)] ∪ c_α([0, θ])` is the boundary of the compact
convex set `K = cap θ f ⊂ P`; `K` lies in both outer half-planes at every `t ∈ [0, θ]`;
`K ∩ {p₂ = 0} = [c_β(θ), c_α(0)]`; and `[x₀ - ℓ, x₀ + ℓ] × [0, 1] ⊂ K`. -/
theorem lemma_13_3_3 (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 ≤ ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) :
    let x₀ := Q1 θ f (θ / 2)
    let ℓ := ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t
    let K := cap θ f
    IsCompact K ∧ Convex ℝ K ∧ frontier K = capCurve θ f ∧
      K ⊆ {p | 0 ≤ p 1 ∧ p 1 ≤ 1} ∧
      (∀ t ∈ Icc 0 θ, ∀ p ∈ K, aval θ f t (p 0) (p 1) ≤ 0 ∧ bval θ f t (p 0) (p 1) ≤ 0) ∧
      K ∩ {p | p 1 = 0} =
        segment ℝ (capPt (Cb1 θ f θ) (Cb2 θ f θ)) (capPt (Ca1 θ f 0) (Ca2 θ f 0)) ∧
      {p | p 0 ∈ Icc (x₀ - ℓ) (x₀ + ℓ) ∧ p 1 ∈ Icc 0 1} ⊆ K := by
  intro x₀ ℓ K
  obtain ⟨-, ⟨hb0, hb0'⟩, ⟨ha0, ha0'⟩, ⟨hbθ, hbθ'⟩, ⟨haθ, haθ'⟩, -⟩ := D.lemma_13_3_2
  refine ⟨D.isCompact_cap, convex_cap θ f,
    (D.frontier_cap_subset hρ hℓ).antisymm (D.capCurve_subset_frontier hρ hℓ),
    fun p hp => ⟨hp.1, hp.2.1⟩, fun t ht p hp => hp.2.2 t ht, ?_, ?_⟩
  · rw [D.botEdge_eq hℓ]
    ext p
    constructor
    · rintro ⟨hpK, h0⟩
      have h1 : InCap θ f (p 0) 0 := (show p 1 = 0 from h0) ▸ hpK
      have l := D.bot_left h1
      have r := D.bot_left (D.cap_reflect h1)
      have hc : Ca1 θ f 0 = Mid θ f - Cb1 θ f θ := by rw [D.Ca1_eq, sub_zero]
      exact ⟨h0, l, by rw [hc]; linarith⟩
    · intro hp
      refine ⟨D.capCurve_subset hρ hℓ (Or.inl (Or.inr ?_)), hp.1⟩
      rw [D.botEdge_eq hℓ]
      exact hp
  · rintro p ⟨hx, hy⟩
    have htop : InCap θ f (p 0) 1 := by
      have : capPt (p 0) 1 ∈ capCurve θ f := Or.inl (Or.inl (Or.inl (by
        rw [D.topEdge_eq hℓ]
        refine ⟨rfl, ?_, ?_⟩
        · show Cb1 θ f 0 ≤ p 0; rw [hb0]; exact hx.1
        · show p 0 ≤ Ca1 θ f θ; rw [ha0]; exact hx.2)))
      exact D.capCurve_subset hρ hℓ this
    have hbot : InCap θ f (p 0) 0 := by
      have : capPt (p 0) 0 ∈ capCurve θ f := Or.inl (Or.inr (by
        rw [D.botEdge_eq hℓ]
        refine ⟨rfl, ?_, ?_⟩
        · show Cb1 θ f θ ≤ p 0; rw [hbθ]; linarith [hx.1]
        · show p 0 ≤ Ca1 θ f 0; rw [haθ]; linarith [hx.2]))
      exact D.capCurve_subset hρ hℓ this
    have h := inCap_combo hy.1 (sub_nonneg.2 hy.2) (by ring) htop hbot
    show InCap θ f (p 0) (p 1)
    convert h using 1 <;> ring

end BalancedDatum

end Ch13

end AngledSofa
