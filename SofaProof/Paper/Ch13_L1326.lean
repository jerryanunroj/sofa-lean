import SofaProof.FiveSofa.SliceAssembly

/-!
# Lemma 13.2.6 (Shape of a wedge) for an arbitrary arm length

The open wedge `W(t) = {p : A_p(t) < 0, B_p(t) < 0}` is `FiveSofa.InWedge θ f t` (with
`A = aval + 1`, `B = bval + 1`).  For `0 < θ < π`, every continuous `f` and `0 < t < θ`:

* `W(t) = q(t) + {r u_γ : r > 0, π + t < γ < 2π + t - θ}`, and all these directions point
  strictly downward (`lemma_13_2_6_polar`);
* (a) if `q₂(t) ≤ 0`, then `W(t)` misses `{p₂ ≥ 0}` (`lemma_13_2_6_a`);
* (b) if `q₂(t) > 0`, then `W(t) ∩ {p₂ > 0}` is the open triangle `T(t)` with vertices `q(t)`,
  `X_β(t)`, `X_α(t)`, written with positive barycentric coordinates.  Here `X_β(t)`, `X_α(t)`
  are the floor points of the lines through `q(t)` with directions `u_t`, `u_{t-θ}`
  (`FiveSofa.Lw θ f t 0`, `Rw θ f t 0`).  Also `W(t) ∩ {p₂ = 0}` is the open segment
  `(X_β(t), X_α(t))`, and `X_β(t)₁ < X_α(t)₁` (`lemma_13_2_6_b`);
* for `t ∈ {0, θ}`, `W(t) ⊂ {p₂ < 0}` (`lemma_13_2_6_ends`).
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set FiveSofa

variable {θ : ℝ} {f : ℝ → ℝ}

/-- **Lemma 13.2.6**, the polar description: for `0 < t < θ < π`, `p ∈ W(t)` if and only if
`p = q(t) + r (cos γ, sin γ)` with `r > 0` and `π + t < γ < 2π + t - θ`; all such directions
have `sin γ < 0`. -/
theorem lemma_13_2_6_polar (h0 : 0 < θ) (hπ : θ < π) {t : ℝ} (ht : t ∈ Ioo 0 θ) (x y : ℝ) :
    (InWedge θ f t x y ↔ ∃ r > 0, ∃ γ ∈ Ioo (π + t) (2 * π + t - θ),
      x = Q1 θ f t + r * cos γ ∧ y = Q2 θ f t + r * sin γ) ∧
    ∀ γ ∈ Ioo (π + t) (2 * π + t - θ), sin γ < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hdown : ∀ γ ∈ Ioo (π + t) (2 * π + t - θ), sin γ < 0 := by
    intro γ hγ
    rw [show γ = (γ - 2 * π) + 2 * π by ring, sin_add_two_pi]
    apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [hγ.1, hγ.2, ht.1, ht.2]
  refine ⟨?_, hdown⟩
  rw [inWedge_iff hs.ne']
  constructor
  · rintro ⟨hA, hB⟩
    set u := x - Q1 θ f t
    set v := y - Q2 θ f t
    set r := Real.sqrt (u ^ 2 + v ^ 2)
    set P := u * cos t + v * sin t
    set B := -(u * sin t) + v * cos t
    have hPB : P ^ 2 + B ^ 2 = u ^ 2 + v ^ 2 := by
      simp only [P, B]; linear_combination (u ^ 2 + v ^ 2) * sin_sq_add_cos_sq t
    have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
    have hr : 0 < r := by
      apply sqrt_pos.2; nlinarith [sq_nonneg P]
    have hPr : P / r ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
      constructor <;> nlinarith [sq_nonneg (P + r), sq_nonneg (P - r)]
    set α := arccos (P / r)
    have hcα : cos α = P / r := cos_arccos hPr.1 hPr.2
    have hsα : sin α = -B / r := by
      rw [sin_arccos]
      have : 1 - (P / r) ^ 2 = (-B / r) ^ 2 := by
        field_simp; nlinarith
      rw [this, sqrt_sq]
      exact div_nonneg (by linarith) hr.le
    have hα0 : 0 < α := by
      apply arccos_pos.2
      rw [div_lt_one hr]
      by_contra hle; push Not at hle
      have : B ^ 2 ≤ 0 := by nlinarith
      nlinarith
    have hαπ : α < π := by
      apply arccos_lt_pi.2
      rw [lt_div_iff₀ hr]
      by_contra hle; push Not at hle
      have : B ^ 2 ≤ 0 := by nlinarith
      nlinarith
    -- the coordinates of `(u, v)` in terms of `α`
    have hu : u = r * cos (t + 2 * π - α) := by
      rw [show t + 2 * π - α = (t - α) + 2 * π by ring, cos_add_two_pi, cos_sub, hcα, hsα]
      field_simp
      simp only [P, B]
      linear_combination (-u) * sin_sq_add_cos_sq t
    have hv : v = r * sin (t + 2 * π - α) := by
      rw [show t + 2 * π - α = (t - α) + 2 * π by ring, sin_add_two_pi, sin_sub, hcα, hsα]
      field_simp
      simp only [P, B]
      linear_combination (-v) * sin_sq_add_cos_sq t
    -- `A < 0` forces `α > θ`
    have hαθ : θ < α := by
      have eA : u * sin (θ - t) + v * cos (θ - t) = r * sin (θ - α) := by
        rw [hu, hv, show t + 2 * π - α = (t - α) + 2 * π by ring, cos_add_two_pi,
          sin_add_two_pi, show θ - α = (θ - t) + (t - α) by ring, sin_add]
        ring
      rw [eA] at hA
      by_contra hle; push Not at hle
      have : 0 ≤ sin (θ - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith
    refine ⟨r, hr, t + 2 * π - α, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simp only [u] at hu; linarith
    · simp only [v] at hv; linarith
  · rintro ⟨r, hr, γ, hγ, rfl, rfl⟩
    have e1 : (Q1 θ f t + r * cos γ - Q1 θ f t) * sin (θ - t) +
        (Q2 θ f t + r * sin γ - Q2 θ f t) * cos (θ - t) = r * sin (γ + (θ - t)) := by
      rw [sin_add]; ring
    have e2 : -((Q1 θ f t + r * cos γ - Q1 θ f t) * sin t) +
        (Q2 θ f t + r * sin γ - Q2 θ f t) * cos t = r * sin (γ - t) := by
      rw [sin_sub]; ring
    rw [e1, e2]
    constructor
    · apply mul_neg_of_pos_of_neg hr
      have := hdown (γ + (θ - t) - θ + t) (by constructor <;> linarith [hγ.1, hγ.2])
      rw [show γ + (θ - t) = (γ + (θ - t) - 2 * π) + 2 * π by ring, sin_add_two_pi]
      apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [hγ.1, hγ.2, ht.1, ht.2]
    · apply mul_neg_of_pos_of_neg hr
      rw [show γ - t = (γ - t - 2 * π) + 2 * π by ring, sin_add_two_pi]
      apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [hγ.1, hγ.2, ht.1, ht.2]

/-- **Lemma 13.2.6(a)**: if `q₂(t) ≤ 0`, the wedge `W(t)` misses the closed upper half-plane. -/
theorem lemma_13_2_6_a (h0 : 0 < θ) (hπ : θ < π) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : Q2 θ f t ≤ 0) {x y : ℝ} (hy : 0 ≤ y) : ¬ InWedge θ f t x y := fun hw =>
  absurd ((lt_Q2_of_inWedge h0 hπ ht hw).trans_le hq) (not_lt.2 hy)

/-- **Lemma 13.2.6(b)**: if `q₂(t) > 0`, then `W(t) ∩ {p₂ > 0}` is the open triangle with
vertices `q(t)`, `X_β(t) = (Lw θ f t 0, 0)` and `X_α(t) = (Rw θ f t 0, 0)` (positive barycentric
coordinates), `W(t) ∩ {p₂ = 0}` is the open segment `(X_β(t), X_α(t))`, and
`X_β(t)₁ < X_α(t)₁`. -/
theorem lemma_13_2_6_b (h0 : 0 < θ) (hπ : θ < π) {t : ℝ} (ht : t ∈ Ioo 0 θ)
    (hq : 0 < Q2 θ f t) :
    (∀ x y, (InWedge θ f t x y ∧ 0 < y) ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
        x = a * Q1 θ f t + b * Lw θ f t 0 + c * Rw θ f t 0 ∧ y = a * Q2 θ f t) ∧
    (∀ x, InWedge θ f t x 0 ↔ x ∈ Ioo (Lw θ f t 0) (Rw θ f t 0)) ∧
    Lw θ f t 0 < Rw θ f t 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 := sin_pos_of_mem_Ioo h0 hπ ht
  have h2 := sin_sub_pos_of_mem_Ioo h0 hπ ht
  have hθs : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · rw [inWedge_iff hs.ne']
    set q1 := Q1 θ f t
    set q2 := Q2 θ f t
    have eL : Lw θ f t 0 = q1 - q2 * cos t / sin t := by simp only [Lw, q1, q2]; ring
    have eR : Rw θ f t 0 = q1 + q2 * cos (θ - t) / sin (θ - t) := by simp only [Rw, q1, q2]; ring
    rw [eL, eR]
    constructor
    · rintro ⟨⟨hA, hB⟩, hy⟩
      set A := (x - q1) * sin (θ - t) + (y - q2) * cos (θ - t)
      set B := -((x - q1) * sin t) + (y - q2) * cos t
      have hy' : (y - q2) * sin θ = sin t * A + sin (θ - t) * B := by
        simp only [A, B]; rw [hθs]; ring
      refine ⟨y / q2, -A * sin t / (q2 * sin θ), -B * sin (θ - t) / (q2 * sin θ),
        div_pos hy hq, ?_, ?_, ?_, ?_, ?_⟩
      · apply div_pos (by nlinarith) (by positivity)
      · apply div_pos (by nlinarith) (by positivity)
      · field_simp; linarith
      · -- recover `x` from `A` and `B`
        have hx : (x - q1) * sin θ = cos t * A - cos (θ - t) * B := by
          simp only [A, B]; rw [hθs]; ring
        have key : y / q2 * q1 + -A * sin t / (q2 * sin θ) * (q1 - q2 * cos t / sin t) +
            -B * sin (θ - t) / (q2 * sin θ) * (q1 + q2 * cos (θ - t) / sin (θ - t)) =
            q1 * ((y - (sin t * A + sin (θ - t) * B) / sin θ) / q2) +
              (cos t * A - cos (θ - t) * B) / sin θ := by
          field_simp; ring
        rw [key]
        have e1 : y - (sin t * A + sin (θ - t) * B) / sin θ = q2 := by
          rw [← hy']; field_simp; ring
        have e2 : (cos t * A - cos (θ - t) * B) / sin θ = x - q1 := by
          rw [← hx]; field_simp
        rw [e1, e2, div_self hq.ne']; ring
      · field_simp
    · rintro ⟨a, b, c, ha, hb, hc, habc, rfl, rfl⟩
      have hxq : a * q1 + b * (q1 - q2 * cos t / sin t) + c * (q1 + q2 * cos (θ - t) / sin (θ - t))
          - q1 = -b * q2 * cos t / sin t + c * q2 * cos (θ - t) / sin (θ - t) := by
        have : a = 1 - b - c := by linarith
        subst this; ring
      have hyq : a * q2 - q2 = -(b + c) * q2 := by
        have : a = 1 - b - c := by linarith
        subst this; ring
      refine ⟨⟨?_, ?_⟩, mul_pos ha hq⟩
      · rw [hxq, hyq]
        have e : (-b * q2 * cos t / sin t + c * q2 * cos (θ - t) / sin (θ - t)) * sin (θ - t) +
            -(b + c) * q2 * cos (θ - t) = -(b * q2 * sin θ / sin t) := by
          rw [hθs]; field_simp; ring
        rw [e]
        have : 0 < b * q2 * sin θ / sin t := by positivity
        linarith
      · rw [hxq, hyq]
        have e : -((-b * q2 * cos t / sin t + c * q2 * cos (θ - t) / sin (θ - t)) * sin t) +
            -(b + c) * q2 * cos t = -(c * q2 * sin θ / sin (θ - t)) := by
          rw [hθs]; field_simp; ring
        rw [e]
        have : 0 < c * q2 * sin θ / sin (θ - t) := by positivity
        linarith
  · rw [inWedge_iff_slice h0 hπ ht]; rfl
  · have := Rw_sub_Lw (f := f) h0 hπ ht 0
    have : 0 < (Q2 θ f t - 0) * sin θ / (sin t * sin (θ - t)) := by
      apply div_pos (by nlinarith) (by positivity)
    linarith

/-- **Lemma 13.2.6**, the endpoints: for `t ∈ {0, θ}`, `W(t) ⊂ {p₂ < 0}`. -/
theorem lemma_13_2_6_ends (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f) {t : ℝ}
    (ht : t = 0 ∨ t = θ) {x y : ℝ} (hw : InWedge θ f t x y) : y < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hq0 : Q2 θ f 0 = 0 := by simp [Q2, Y2_zero]
  have hqθ : Q2 θ f θ = 0 := by
    have := Q2_sub hs.ne' hf (θ := θ) (f := f) 0
    rw [sub_zero] at this; rw [this, hq0]
  have htI : t ∈ Icc 0 θ := by rcases ht with rfl | rfl <;> constructor <;> linarith
  have := lt_Q2_of_inWedge h0 hπ htI hw
  rcases ht with rfl | rfl
  · rwa [hq0] at this
  · rwa [hqθ] at this

end Ch13

end AngledSofa
