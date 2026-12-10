import SofaProof.Obtuse.PatternI.S2088Defs
import SofaProof.Obtuse.PatternI.Ch20SinThetaC

/-!
# Lemma 20.7.1: corner height from interval projection

For `π/2 < θ ≤ θc` and a maximizing cap `K` with an unseparated generating set `S` (the
hypotheses `UnsepMax θ K S` of Theorem 20.8.8), the inner corner satisfies `q₂ ≤ 1` on `[0, θ]`.

## Proof

Write `a = h_K(α(t))`, `b = h_K(β(t))`, `T = θ − t`. By Lemma 2.4.2,
`q₂ s = (a − 1) sin t + (b − 1) sin T`.

* At `t = 0` and `t = θ` this gives `q₂ = 0`, since `h_K(π/2) = 1`.
* On `[θ − π/2, π/2]` this is the argument of Lemma 20.1.3. Suppose `q₂ > 1` and put
  `ε = q₂ − 1`. Every `z ∈ S` has `z₂ ≤ 1` and lies outside the wedge `W_K(t)`. Points on the
  `α` side satisfy `(z₁ − q₁) sin T ≥ ε cos T`, and points on the `β` side satisfy
  `(z₁ − q₁) sin t ≤ −ε cos t`. The two contact points of `S` lie on opposite sides, so some
  abscissa strictly between the two bounds lies in the interval `projX S`. The point of `S`
  above it lies on neither side, which is a contradiction.
* On `(0, θ − π/2)` and `(π/2, θ)` this is Corollary 19.5.3 (via Proposition 19.1.2,
  the top line, using `s² + s > 1`). We show that
  `D(t) = (a − 1 − cos T)/sin T + (b − 1 − cos t)/sin t`, which has the sign of `q₂ − 1`, is
  a supremum of functions `p₁ − p'₁ + φ_{p₂−1}(θ − t) + φ_{p'₂−1}(t)` with
  `p, p' ∈ K` and `φ_k(x) = (k cos x − 1)/sin x`. Each of these is nondecreasing on
  `(0, θ − π/2]` and nonincreasing on `[π/2, θ)`, so `D(t) ≤ D(θ − π/2) ≤ 0`, respectively
  `D(t) ≤ D(π/2) ≤ 0`, by the middle case.

## Main results

* `C2071.cornerH_le_one_mid`: the middle range, from the interval projection of `S`.
* `C2071.lem2071 : Lem2071`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace C2071

variable {θ : ℝ}

/-! ## Coordinates -/

theorem inner_u_al_coord (θ t : ℝ) (w : ℝ²) :
    ⟪w, u (al θ t)⟫ = w 0 * sin (θ - t) + w 1 * cos (θ - t) := by
  rw [u_al_eq_nv, inner_nv]

theorem inner_u_be_coord (t : ℝ) (w : ℝ²) :
    ⟪w, u (be t)⟫ = -(w 0 * sin t) + w 1 * cos t := by
  rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg]; ring

theorem sin_eq_split (θ t : ℝ) : sin θ = sin t * cos (θ - t) + cos t * sin (θ - t) := by
  conv_lhs => rw [show θ = t + (θ - t) by ring]
  rw [sin_add]

/-- Lemma 2.4.2 in coordinates: `q₂ s = (a − 1) sin t + (b − 1) sin(θ − t)`. -/
theorem cornerH_mul_sin (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    cornerH θ K t * sin θ =
      (supportFn K (al θ t) - 1) * sin t + (supportFn K (be t) - 1) * sin (θ - t) := by
  have hA := inner_innerC_u_al hs hc K t
  have hB := inner_innerC_u_be hs hc K t
  rw [inner_u_al_coord] at hA
  rw [inner_u_be_coord] at hB
  unfold cornerH
  rw [sin_eq_split θ t, ← hA, ← hB]; ring

/-! ## The function `D` -/

/-- `D(t) = (a − 1 − cos T)/sin T + (b − 1 − cos t)/sin t`, with `T = θ − t`. -/
def Dfun (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  (supportFn K (al θ t) - 1 - cos (θ - t)) / sin (θ - t) +
    (supportFn K (be t) - 1 - cos t) / sin t

theorem Dfun_mul (K : Set ℝ²) (t : ℝ) (h1 : sin t ≠ 0) (h2 : sin (θ - t) ≠ 0) :
    Dfun θ K t * (sin t * sin (θ - t)) =
      (supportFn K (al θ t) - 1) * sin t + (supportFn K (be t) - 1) * sin (θ - t) -
        sin θ := by
  rw [sin_eq_split θ t]
  unfold Dfun
  field_simp
  ring

/-- `q₂ ≤ 1` if and only if `D ≤ 0`, for `0 < t < θ`. -/
theorem cornerH_le_one_iff (hs : 0 < sin θ) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) {t : ℝ}
    (ht : 0 < sin t) (hT : 0 < sin (θ - t)) :
    cornerH θ K t ≤ 1 ↔ Dfun θ K t ≤ 0 := by
  have e1 := cornerH_mul_sin hs.ne' hc K t
  have e2 := Dfun_mul (θ := θ) K t ht.ne' hT.ne'
  have hp : 0 < sin t * sin (θ - t) := mul_pos ht hT
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h3 := mul_pos hlt hp
    have h4 := mul_le_mul_of_nonneg_right h hs.le
    linarith
  · intro h
    have h3 : Dfun θ K t * (sin t * sin (θ - t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hp.le
    have h4 : cornerH θ K t * sin θ ≤ 1 * sin θ := by linarith
    exact le_of_mul_le_mul_right h4 hs

/-! ## The comparison functions -/

/-- `φ_k(x) = (k cos x − 1)/sin x`. -/
def phiK (k x : ℝ) : ℝ := (k * cos x - 1) / sin x

theorem hasDerivAt_phiK (k x : ℝ) (hx : sin x ≠ 0) :
    HasDerivAt (phiK k) ((cos x - k) / sin x ^ 2) x := by
  have h1 : HasDerivAt (fun y => k * cos y - 1) (k * -sin x) x :=
    ((hasDerivAt_cos x).const_mul k).sub_const 1
  have h2 := h1.div (hasDerivAt_sin x) hx
  refine h2.congr_deriv ?_
  congr 1
  linear_combination -(k * sin_sq_add_cos_sq x)

/-- `H(x) = φ_k(θ − x) + φ_{k'}(x)`. -/
def Hfun (θ k k' x : ℝ) : ℝ := phiK k (θ - x) + phiK k' x

theorem hasDerivAt_Hfun (θ k k' x : ℝ) (hx : sin x ≠ 0) (hT : sin (θ - x) ≠ 0) :
    HasDerivAt (Hfun θ k k')
      ((k - cos (θ - x)) / sin (θ - x) ^ 2 + (cos x - k') / sin x ^ 2) x := by
  have h1 := (hasDerivAt_phiK k (θ - x) hT).comp x ((hasDerivAt_id' x).const_sub θ)
  have h2 := hasDerivAt_phiK k' x hx
  refine (h1.add h2).congr_deriv ?_
  ring

/-- The derivative of `H` is nonnegative on `(0, θ − π/2]`; this uses `s² + s > 1`. -/
theorem deriv_left_nonneg (hθπ : θ < π) (hs : 2 / 3 < sin θ) {k k' x : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 0) (hk' : k' ∈ Icc (-1 : ℝ) 0) (hx0 : 0 < x)
    (hx : x ≤ θ - π / 2) :
    0 ≤ (k - cos (θ - x)) / sin (θ - x) ^ 2 + (cos x - k') / sin x ^ 2 := by
  have hT0 : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hx1 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hcT : cos (θ - x) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])
  have hcT' : -1 ≤ cos (θ - x) := neg_one_le_cos _
  have hcx : sin θ ≤ cos x := by
    rw [← cos_sub_pi_div_two]
    exact cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith [pi_pos]) hx
  have hP1 := sin_sq_add_cos_sq (θ - x)
  have hP2 := sin_sq_add_cos_sq x
  have h1 : -1 ≤ (k - cos (θ - x)) / sin (θ - x) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (neg_nonneg.2 hcT) (by linarith : (0 : ℝ) ≤ 1 + cos (θ - x)),
      hk.1]
  have h2 : 1 ≤ (cos x - k') / sin x ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hcx hcx (by linarith) (by linarith), hk'.2]
  linarith

/-- The derivative of `H` is nonpositive on `[π/2, θ)`; this uses `s² + s > 1`. -/
theorem deriv_right_nonpos (hs : 2 / 3 < sin θ) {k k' x : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 0) (hk' : k' ∈ Icc (-1 : ℝ) 0) (hx0 : π / 2 ≤ x)
    (hx : x < θ) (hθπ : θ < π) :
    (k - cos (θ - x)) / sin (θ - x) ^ 2 + (cos x - k') / sin x ^ 2 ≤ 0 := by
  have hT0 : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hx1 : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hcx : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx0 (by linarith [pi_pos])
  have hcx' : -1 ≤ cos x := neg_one_le_cos _
  have hcT : sin θ ≤ cos (θ - x) := by
    rw [← cos_sub_pi_div_two]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hP1 := sin_sq_add_cos_sq (θ - x)
  have hP2 := sin_sq_add_cos_sq x
  have h1 : (k - cos (θ - x)) / sin (θ - x) ^ 2 ≤ -1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hcT hcT (by linarith) (by linarith), hk.2]
  have h2 : (cos x - k') / sin x ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (neg_nonneg.2 hcx) (by linarith : (0 : ℝ) ≤ 1 + cos x), hk'.1]
  linarith

theorem sin_ne_pair (hθπ : θ < π) {x : ℝ} (h0 : 0 < x) (h1 : x < θ) :
    sin x ≠ 0 ∧ sin (θ - x) ≠ 0 :=
  ⟨(sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne',
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'⟩

theorem Hfun_mono_left (hθπ : θ < π) (hs : 2 / 3 < sin θ) {k k' a b : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 0) (hk' : k' ∈ Icc (-1 : ℝ) 0) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ θ - π / 2) : Hfun θ k k' a ≤ Hfun θ k k' b := by
  have hsin : ∀ x ∈ Icc a b, sin x ≠ 0 ∧ sin (θ - x) ≠ 0 := fun x hx =>
    sin_ne_pair hθπ (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  have hmono : MonotoneOn (Hfun θ k k') (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_Hfun θ k k' x (hsin x hx).1 (hsin x hx).2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsin x (Ioo_subset_Icc_self hx)
      exact (hasDerivAt_Hfun θ k k' x hx'.1 hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsin x (Ioo_subset_Icc_self hx)
      rw [(hasDerivAt_Hfun θ k k' x hx'.1 hx'.2).deriv]
      exact deriv_left_nonneg hθπ hs hk hk' (by linarith [hx.1]) (by linarith [hx.2])
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem Hfun_anti_right (hθπ : θ < π) (hs : 2 / 3 < sin θ) {k k' a b : ℝ}
    (hk : k ∈ Icc (-1 : ℝ) 0) (hk' : k' ∈ Icc (-1 : ℝ) 0) (ha : π / 2 ≤ a) (hab : a ≤ b)
    (hb : b < θ) : Hfun θ k k' b ≤ Hfun θ k k' a := by
  have hsin : ∀ x ∈ Icc a b, sin x ≠ 0 ∧ sin (θ - x) ≠ 0 := fun x hx =>
    sin_ne_pair hθπ (by linarith [hx.1, pi_pos]) (by linarith [hx.2])
  have hanti : AntitoneOn (Hfun θ k k') (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_Hfun θ k k' x (hsin x hx).1 (hsin x hx).2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsin x (Ioo_subset_Icc_self hx)
      exact (hasDerivAt_Hfun θ k k' x hx'.1 hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsin x (Ioo_subset_Icc_self hx)
      rw [(hasDerivAt_Hfun θ k k' x hx'.1 hx'.2).deriv]
      exact deriv_right_nonpos hs hk hk' (by linarith [hx.1]) (by linarith [hx.2]) hθπ
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `D` is the supremum of the functions `c + H`: at a given `x`, the contact points of `K`
give one with equality at `x` that lies below `D` everywhere on `(0, θ)`. -/
theorem exists_H {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ Hstrip)
    (x : ℝ) (hx : sin x ≠ 0) (hT : sin (θ - x) ≠ 0) :
    ∃ c k k' : ℝ, k ∈ Icc (-1 : ℝ) 0 ∧ k' ∈ Icc (-1 : ℝ) 0 ∧ Dfun θ K x = c + Hfun θ k k' x ∧
      ∀ y, 0 < sin y → 0 < sin (θ - y) → c + Hfun θ k k' y ≤ Dfun θ K y := by
  obtain ⟨p, hp, hpa⟩ := exists_supportFn_eq hK hne (al θ x)
  obtain ⟨p', hp', hpb⟩ := exists_supportFn_eq hK hne (be x)
  have key : ∀ y, sin y ≠ 0 → sin (θ - y) ≠ 0 →
      Dfun θ K y - (p 0 - p' 0 + Hfun θ (p 1 - 1) (p' 1 - 1) y) =
        (supportFn K (al θ y) - ⟪p, u (al θ y)⟫) / sin (θ - y) +
          (supportFn K (be y) - ⟪p', u (be y)⟫) / sin y := by
    intro y h1 h2
    rw [inner_u_al_coord, inner_u_be_coord]
    unfold Dfun Hfun phiK
    field_simp
    ring
  have hp1 := hsub hp
  have hp1' := hsub hp'
  refine ⟨p 0 - p' 0, p 1 - 1, p' 1 - 1, ⟨by linarith [hp1.1], by linarith [hp1.2]⟩,
    ⟨by linarith [hp1'.1], by linarith [hp1'.2]⟩, ?_, ?_⟩
  · have := key x hx hT
    simp only [hpa, hpb, sub_self, zero_div, add_zero] at this
    linarith
  · intro y h3 h4
    have := key y h3.ne' h4.ne'
    have e1 := div_nonneg (sub_nonneg.2 (le_supportFn hK hp (al θ y))) h4.le
    have e2 := div_nonneg (sub_nonneg.2 (le_supportFn hK hp' (be y))) h3.le
    linarith

/-! ## The middle range: Lemma 20.1.3 -/

/-- `q₂ ≤ 1` on `[θ − π/2, π/2]`, from the interval projection of `S` (the argument of
Lemma 20.1.3). -/
theorem cornerH_le_one_mid (hθ : π / 2 < θ) (hθπ : θ < π) {K S : Set ℝ²}
    (hS : IsCompact S) (hSne : S.Nonempty) (hSK : S ⊆ K \ nicheI θ K)
    (hKsub : K ⊆ Hstrip) (hsupp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn K ψ)
    (hproj : ∃ a b : ℝ, projX S = Icc a b) {t : ℝ} (ht1 : θ - π / 2 ≤ t)
    (ht2 : t ≤ π / 2) : cornerH θ K t ≤ 1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    linarith
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsT : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht2⟩
  have hcT : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsplit := sin_eq_split θ t
  set q := innerC θ K t with hq
  have hA := inner_innerC_u_al hs.ne' hc K t
  have hB := inner_innerC_u_be hs.ne' hc K t
  rw [inner_u_al_coord] at hA
  rw [inner_u_be_coord] at hB
  -- the two normals lie in `J`
  have hαJ : al θ t ∈ Jθ θ := ⟨by simp only [al]; linarith, by simp only [al]; linarith⟩
  have hβJ : be t ∈ Jθ θ := ⟨by simp only [be]; linarith, by simp only [be]; linarith⟩
  unfold cornerH
  rw [← hq]
  by_contra hcon
  push Not at hcon
  set ε := q 1 - 1 with hε
  have hε0 : 0 < ε := by linarith
  -- every point of `S` is at height at most one
  have hz2 : ∀ z ∈ S, z 1 ≤ 1 := fun z hz => (hKsub (hSK hz).1).2
  -- the two sides
  have sideA : ∀ z ∈ S, supportFn K (al θ t) - 1 ≤ ⟪z, u (al θ t)⟫ →
      ε * cos (θ - t) ≤ (z 0 - q 0) * sin (θ - t) := by
    intro z hz h
    rw [inner_u_al_coord] at h
    have h1 : z 1 - q 1 ≤ -ε := by linarith [hz2 z hz]
    have h2 := mul_le_mul_of_nonneg_right h1 hcT
    nlinarith
  have sideB : ∀ z ∈ S, supportFn K (be t) - 1 ≤ ⟪z, u (be t)⟫ →
      (z 0 - q 0) * sin t ≤ -(ε * cos t) := by
    intro z hz h
    rw [inner_u_be_coord] at h
    have h1 : z 1 - q 1 ≤ -ε := by linarith [hz2 z hz]
    have h2 := mul_le_mul_of_nonneg_right h1 hct
    nlinarith
  -- the abscissa strictly between the two sides
  set m := ε * (sin t * cos (θ - t) - cos t * sin (θ - t)) / (2 * sin t * sin (θ - t))
    with hm
  have hm1 : m * sin (θ - t) < ε * cos (θ - t) := by
    have e : m * sin (θ - t) - ε * cos (θ - t) = -(ε * sin θ) / (2 * sin t) := by
      rw [hm, hsplit]; field_simp; ring
    have : -(ε * sin θ) / (2 * sin t) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by linarith)
    linarith
  have hm2 : -(ε * cos t) < m * sin t := by
    have e : m * sin t + ε * cos t = ε * sin θ / (2 * sin (θ - t)) := by
      rw [hm, hsplit]; field_simp; ring
    have : 0 < ε * sin θ / (2 * sin (θ - t)) := by positivity
    linarith
  -- the contact points
  obtain ⟨zα, hzα, hzαe⟩ := exists_supportFn_eq hS hSne (al θ t)
  obtain ⟨zβ, hzβ, hzβe⟩ := exists_supportFn_eq hS hSne (be t)
  rw [hsupp _ hαJ] at hzαe
  rw [hsupp _ hβJ] at hzβe
  have hα := sideA zα hzα (by linarith)
  have hβ := sideB zβ hzβ (by linarith)
  have hαm : m < zα 0 - q 0 := lt_of_mul_lt_mul_right (hm1.trans_le hα) hsT.le
  have hβm : zβ 0 - q 0 < m := lt_of_mul_lt_mul_right (hβ.trans_lt hm2) hst.le
  obtain ⟨a₀, b₀, hab⟩ := hproj
  have hmemα : zα 0 ∈ Icc a₀ b₀ := hab ▸ ⟨zα, hzα, rfl⟩
  have hmemβ : zβ 0 ∈ Icc a₀ b₀ := hab ▸ ⟨zβ, hzβ, rfl⟩
  have hmid : q 0 + m ∈ projX S := by
    rw [hab]; exact ⟨by linarith [hmemβ.1], by linarith [hmemα.2]⟩
  obtain ⟨z, hz, hz0⟩ := hmid
  have hzn : z ∉ wedgeS θ K t := fun hw =>
    (hSK hz).2 (mem_iUnion₂.2 ⟨t, ⟨by linarith, by linarith⟩, hw⟩)
  have hor : supportFn K (al θ t) - 1 ≤ ⟪z, u (al θ t)⟫ ∨
      supportFn K (be t) - 1 ≤ ⟪z, u (be t)⟫ := by
    by_contra hno
    push Not at hno
    exact hzn ⟨hno.1, hno.2⟩
  have hzm : z 0 - q 0 = m := by simp only at hz0; linarith
  rcases hor with h | h
  · have := sideA z hz h
    rw [hzm] at this
    linarith
  · have := sideB z hz h
    rw [hzm] at this
    linarith

/-! ## Lemma 20.7.1 -/

/-- **Lemma 20.7.1** (corner height from interval projection). -/
theorem lem2071 : Lem2071 := by
  intro θ h0 hθc K S hU t ht
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs2 : 2 / 3 < sin θ := two_thirds_lt_sin two_thirds_lt_sin_θc h0 hθc
  have hs : 0 < sin θ := by linarith
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    linarith
  have hcap := hU.cap
  have hmid : ∀ x, θ - π / 2 ≤ x → x ≤ π / 2 → cornerH θ K x ≤ 1 := fun x h1 h2 =>
    cornerH_le_one_mid h0 hθπ hU.compact hU.nonempty hU.sub hcap.subset hU.supp hU.proj h1 h2
  rcases ht.1.eq_or_lt with ht0 | ht0
  · -- `t = 0`
    subst ht0
    have e := cornerH_mul_sin hs.ne' hc K 0
    have hb : be 0 = π / 2 := by simp [be]
    rw [hb, hcap.supp_top, sin_zero] at e
    have : cornerH θ K 0 = 0 := by
      have : cornerH θ K 0 * sin θ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hs.ne'
    linarith
  rcases ht.2.eq_or_lt with htθ | htθ
  · -- `t = θ`
    subst htθ
    have e := cornerH_mul_sin hs.ne' hc K t
    have ha : al t t = π / 2 := by simp [al]
    rw [ha, hcap.supp_top] at e
    simp only [sub_self, sin_zero, zero_mul, mul_zero, add_zero] at e
    have : cornerH t K t = 0 := by
      have : cornerH t K t * sin t = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hs.ne'
    linarith
  have hsp : ∀ x, 0 < x → x < θ → 0 < sin x ∧ 0 < sin (θ - x) := fun x h1 h2 =>
    ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith), sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith)⟩
  obtain ⟨hst, hsT⟩ := hsp t ht0 htθ
  rw [cornerH_le_one_iff hs hc K hst hsT]
  obtain ⟨c, k, k', hk, hk', hDt, hle⟩ :=
    exists_H hcap.isCompact hcap.nonempty hcap.subset t hst.ne' hsT.ne'
  rcases lt_or_ge t (θ - π / 2) with hl | hl
  · -- `0 < t < θ − π/2`: compare with `θ − π/2`
    have hm := Hfun_mono_left hθπ hs2 hk hk' ht0 hl.le le_rfl
    obtain ⟨h1, h2⟩ := hsp (θ - π / 2) (by linarith) (by linarith [pi_pos])
    have hD2 := hle _ h1 h2
    have hq2 := (cornerH_le_one_iff hs hc K h1 h2).1 (hmid _ le_rfl (by linarith))
    linarith
  rcases le_or_gt t (π / 2) with hr | hr
  · exact (cornerH_le_one_iff hs hc K hst hsT).1 (hmid t hl hr)
  · -- `π/2 < t < θ`: compare with `π/2`
    have hm := Hfun_anti_right hθπ hs2 hk hk' le_rfl hr.le htθ
    obtain ⟨h1, h2⟩ := hsp (π / 2) (by linarith [pi_pos]) h0
    have hD2 := hle _ h1 h2
    have hq2 := (cornerH_le_one_iff hs hc K h1 h2).1 (hmid _ (by linarith) le_rfl)
    linarith

end C2071

end AngledSofa.Obtuse.PatternI
