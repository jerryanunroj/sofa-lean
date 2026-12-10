import SofaProof.Obtuse.Interfaces

/-!
# Lemma 19.8.1 (angle comparison)

For `0 < ϕ < θ < π` put `L(ϕ, θ) = cos((2ϕ − θ)/4) / cos(θ/4) ≥ 1`. Lemma 19.8.1 states that
`L(ϕ, θ)⁻¹ S ∈ S_I(ϕ)` for every `S ∈ S_I(θ)`, hence `µ*_I(θ) ≤ L(ϕ, θ)² µ*_I(ϕ)`.

We follow the printed proof. Write `n(γ) = (sin γ, cos γ)`, so that the outer normals of the
hallway turned by `t` are `u_α(t) = n(θ − t)` and `u_β(t) = n(−t)`. For a point `p` the
statement `WB S p γ c` says that every `r ∈ S` has `(r − p) · n(γ) ≤ c`; this is
`D_p(n(γ)) ≤ c` in the notation of (19.17).

## Main statements

* `exists_subset_hallAt_iff_wb`: the wedge criterion (Lemma 4.1.1) in pairwise form: `S` fits
  a hallway turned by `t` iff every `p ∈ S` has `D_p(n(θ − t)) ≤ 1` or `D_p(n(−t)) ≤ 1`.
* `WB.interp`: the interpolation (19.17) of wall distances.
* `ratio_eq_fac`, `Lfac_eq_fac`: the one-wall factor `(sin a + sin d)/sin(a + d)` and
  `L(ϕ, θ)` in terms of `fac x = (1 + x)/(1 − x)` and half-angle tangents.
* `exists_split`: the sharing of the extra angle `h = θ − ϕ` ("Sharing the extra angle" in the
  printed proof). The printed proof uses the convexity of the allowance `H`; we prove the
  needed inequality `H(a) + H(b) ≥ h` algebraically, from `tan(a/2) tan(b/2) ≤ tan²(ϕ/4)`.
* `lem1981_mem`: **Lemma 19.8.1**, `L(ϕ, θ)⁻¹ S ∈ S_I(ϕ)`.
* `lem1981`: **Lemma 19.8.1**, `µ*_I(θ) ≤ L(ϕ, θ)² µ*_I(ϕ)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal Pointwise

/-! ## Normals and wall bounds -/

/-- `n(γ) = (sin γ, cos γ)` (Section 19.7). -/
def nv (γ : ℝ) : ℝ² := !₂[sin γ, cos γ]

theorem u_al_eq_nv (θ t : ℝ) : u (al θ t) = nv (θ - t) := u_al θ t

theorem u_be_eq_nv (t : ℝ) : u (be t) = nv (-t) := by
  rw [u_be, nv, sin_neg, cos_neg]

theorem inner_nv (w : ℝ²) (γ : ℝ) : ⟪w, nv γ⟫ = w 0 * sin γ + w 1 * cos γ := by
  rw [inner_eq]; simp [nv]

/-- `WB S p γ c`: every `r ∈ S` has `(r − p) · n(γ) ≤ c`, i.e. `D_p(n(γ)) ≤ c` in (19.17). -/
def WB (S : Set ℝ²) (p : ℝ²) (γ c : ℝ) : Prop := ∀ r ∈ S, ⟪r - p, nv γ⟫ ≤ c

theorem WB.mono {S : Set ℝ²} {p : ℝ²} {γ c c' : ℝ} (h : WB S p γ c) (hc : c ≤ c') :
    WB S p γ c' := fun r hr => (h r hr).trans hc

/-- In the strip `P` the vertical wall distance is at most one. -/
theorem wb_zero {S : Set ℝ²} (hP : S ⊆ Hstrip) {p : ℝ²} (hp : p ∈ S) : WB S p 0 1 := by
  intro r hr
  have h1 := hP hr
  have h2 := hP hp
  simp only [Hstrip, mem_ofPred_eq] at h1 h2
  rw [inner_nv, sin_zero, cos_zero]
  simp only [PiLp.sub_apply]
  linarith

/-- The wedge criterion (Lemma 4.1.1) in pairwise form. -/
theorem exists_subset_hallAt_iff_wb {θ t : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hne : S.Nonempty) :
    (∃ y, S ⊆ hallAt θ t y) ↔ ∀ p ∈ S, WB S p (θ - t) 1 ∨ WB S p (-t) 1 := by
  constructor
  · rintro ⟨y, hy⟩ p hp
    have hpm := mem_hallAt_iff_sub.1 (hy hp)
    rcases hpm.2.2 with h | h
    · left
      intro r hr
      have hr' := (mem_hallAt_iff_sub.1 (hy hr)).1
      rw [← u_al_eq_nv, show r - p = (r - y) - (p - y) by abel, inner_sub_left]
      linarith
    · right
      intro r hr
      have hr' := (mem_hallAt_iff_sub.1 (hy hr)).2.1
      rw [← u_be_eq_nv, show r - p = (r - y) - (p - y) by abel, inner_sub_left]
      linarith
  · intro h
    refine ⟨outerC θ S t, fun p hp => ?_⟩
    rw [mem_hallAt_iff_sub, inner_sub_left, inner_sub_left, inner_outerC_u_al hθ,
      inner_outerC_u_be hθ]
    refine ⟨by linarith [le_supportFn hS hp (al θ t)], by linarith [le_supportFn hS hp (be t)],
      ?_⟩
    rcases h p hp with h | h
    · left
      have : supportFn S (al θ t) ≤ ⟪p, u (al θ t)⟫ + 1 :=
        (supportFn_le_iff hS hne _ _).2 fun r hr => by
          have := h r hr
          rw [← u_al_eq_nv, inner_sub_left] at this
          linarith
      linarith
    · right
      have : supportFn S (be t) ≤ ⟪p, u (be t)⟫ + 1 :=
        (supportFn_le_iff hS hne _ _).2 fun r hr => by
          have := h r hr
          rw [← u_be_eq_nv, inner_sub_left] at this
          linarith
      linarith

/-! ## The interpolation (19.17) -/

theorem sin_mul_inner_nv (w : ℝ²) (a x b : ℝ) :
    sin (b - a) * ⟪w, nv x⟫ = sin (b - x) * ⟪w, nv a⟫ + sin (x - a) * ⟪w, nv b⟫ := by
  simp only [inner_nv, sin_sub]; ring

/-- **(19.17)**: for `a ≤ x ≤ b` with `0 < b − a < π`, wall distances interpolate. -/
theorem WB.interp {S : Set ℝ²} {p : ℝ²} {a x b c₁ c₂ : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hab : a < b) (hπ : b - a < π) (h₁ : WB S p a c₁) (h₂ : WB S p b c₂) :
    WB S p x ((sin (b - x) * c₁ + sin (x - a) * c₂) / sin (b - a)) := by
  intro r hr
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have h1 : 0 ≤ sin (b - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (x - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [le_div_iff₀ hs, mul_comm, sin_mul_inner_nv]
  nlinarith [mul_le_mul_of_nonneg_left (h₁ r hr) h1, mul_le_mul_of_nonneg_left (h₂ r hr) h2]

/-! ## Factors -/

/-- `fac x = (1 + x)/(1 − x)`. -/
def fac (x : ℝ) : ℝ := (1 + x) / (1 - x)

theorem fac_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) : fac x ≤ fac y := by
  unfold fac
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_fac {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ fac x := by
  unfold fac
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem cos_ratio_eq_fac {α δ : ℝ} (hα : 0 < cos α) (hδ : 0 < cos δ) (h : 0 < cos (α + δ)) :
    cos (α - δ) / cos (α + δ) = fac (tan α * tan δ) := by
  unfold fac
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_sub]
  rw [cos_add] at h ⊢
  have : cos α * cos δ - sin α * sin δ ≠ 0 := h.ne'
  field_simp

/-- The one-wall factor in half angles: `(sin 2α + sin 2δ)/sin(2α + 2δ) = fac(tan α tan δ)`. -/
theorem ratio_eq_fac {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (h0 : 0 < α + δ) (h1 : α + δ < π / 2) :
    (sin (2 * α) + sin (2 * δ)) / sin (2 * α + 2 * δ) = fac (tan α * tan δ) := by
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcδ : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc : 0 < cos (α + δ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 < sin (α + δ) := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [← cos_ratio_eq_fac hcα hcδ hc]
  have e1 : sin (2 * α + 2 * δ) = 2 * sin (α + δ) * cos (α + δ) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : sin (2 * α) + sin (2 * δ) = 2 * sin (α + δ) * cos (α - δ) := by
    rw [sin_two_mul, sin_two_mul, sin_add, cos_sub]
    have := sin_sq_add_cos_sq α
    have := sin_sq_add_cos_sq δ
    linear_combination (-2 * sin α * cos α) * (sin_sq_add_cos_sq δ) +
      (-2 * sin δ * cos δ) * (sin_sq_add_cos_sq α)
  rw [e1, e2]
  field_simp

/-- `L(ϕ, θ) = cos((2ϕ − θ)/4) / cos(θ/4)` (Lemma 19.8.1). -/
def Lfac (ϕ θ : ℝ) : ℝ := cos ((2 * ϕ - θ) / 4) / cos (θ / 4)

theorem Lfac_eq_fac {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) :
    Lfac ϕ θ = fac (tan (ϕ / 4) * tan ((θ - ϕ) / 4)) := by
  unfold Lfac
  rw [show (2 * ϕ - θ) / 4 = ϕ / 4 - (θ - ϕ) / 4 by ring,
    show θ / 4 = ϕ / 4 + (θ - ϕ) / 4 by ring]
  exact cos_ratio_eq_fac (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)

theorem tan_quarter_bounds {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    0 < tan (x / 4) ∧ tan (x / 4) < 1 := by
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [pi_pos]) (by linarith)

theorem one_le_Lfac {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) : 1 ≤ Lfac ϕ θ := by
  rw [Lfac_eq_fac h0 h1 h2]
  obtain ⟨a0, a1⟩ := tan_quarter_bounds h0 (h1.trans h2)
  obtain ⟨b0, b1⟩ := tan_quarter_bounds (sub_pos.2 h1) (by linarith)
  exact one_le_fac (by positivity) (by nlinarith)

theorem Lfac_pos {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) : 0 < Lfac ϕ θ :=
  zero_lt_one.trans_le (one_le_Lfac h0 h1 h2)

/-! ## Tangent identities -/

theorem tan_add_of_cos_pos {x y : ℝ} (hx : 0 < cos x) (hy : 0 < cos y) (h : 0 < cos (x + y)) :
    tan (x + y) * (1 - tan x * tan y) = tan x + tan y := by
  have e : 1 - tan x * tan y = cos (x + y) / (cos x * cos y) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_add]; field_simp
  rw [e, tan_eq_sin_div_cos (x + y), div_mul_div_comm, mul_comm (cos (x + y)),
    mul_div_mul_right _ _ h.ne', sin_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp

theorem tan_sub_of_cos_pos {x y : ℝ} (hx : 0 < cos x) (hy : 0 < cos y) (h : 0 < cos (x - y)) :
    tan (x - y) * (1 + tan x * tan y) = tan x - tan y := by
  have e : 1 + tan x * tan y = cos (x - y) / (cos x * cos y) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_sub]; field_simp
  rw [e, tan_eq_sin_div_cos (x - y), div_mul_div_comm, mul_comm (cos (x - y)),
    mul_div_mul_right _ _ h.ne', sin_sub, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp

/-- `tan α tan β ≤ tan²((α + β)/2)` for `α, β ∈ [0, π/2)` with `α + β < π/2`. -/
theorem tan_mul_tan_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β < π / 2) :
    tan α * tan β ≤ tan ((α + β) / 2) ^ 2 := by
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hC : 0 < cos (α + β) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  set τ := (α + β) / 2 with hτ
  have hcτ : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hab : α + β = 2 * τ := by rw [hτ]; ring
  have hcos2 : cos (α + β) = cos τ ^ 2 - sin τ ^ 2 := by rw [hab, cos_two_mul']
  have hone := sin_sq_add_cos_sq τ
  have hsub : cos (α - β) ≤ 1 := cos_le_one _
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_pow,
    div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [cos_add] at hC hcos2
  rw [cos_sub] at hsub
  -- `cos²τ = (1 + C)/2`, `sin²τ = (1 − C)/2` with `C = cos(α + β)`.
  have e1 : cos τ ^ 2 = (1 + (cos α * cos β - sin α * sin β)) / 2 := by linarith
  have e2 : sin τ ^ 2 = (1 - (cos α * cos β - sin α * sin β)) / 2 := by linarith
  rw [e1, e2]
  nlinarith [mul_nonneg hC.le (sub_nonneg.2 hsub)]

/-! ## Sharing the extra angle -/

/-- The algebra behind the sharing: `B (Q − r/A) ≤ r (1 + Q r/A)` with `r = Tk`, from the
tangent relations `P(1 − AB) = A + B`, `P(1 − T²) = 2T`, `Q(1 − k²) = 2k` and `AB ≤ T²`. -/
theorem split_final {A B T k Q P : ℝ} (hA0 : 0 < A) (hB0 : 0 < B) (hT0 : 0 < T) (hT1 : T < 1)
    (hk0 : 0 < k) (hk1 : k < 1) (hAB : A * B ≤ T ^ 2) (hP : P * (1 - A * B) = A + B)
    (hP2 : P * (1 - T * T) = T + T) (hQ2 : Q * (1 - k * k) = k + k) :
    B * (Q - T * k / A) ≤ T * k * (1 + Q * (T * k / A)) := by
  have h1T : 0 < 1 - T ^ 2 := by nlinarith
  have h1k : 0 < 1 - k ^ 2 := by nlinarith
  have hD : 0 < (1 - k ^ 2) * (1 - T ^ 2) := mul_pos h1k h1T
  have hTk : T * k < 1 := by nlinarith
  have key : Q * (A * B - (T * k) ^ 2) ≤ T * k * (A + B) := by
    refine le_of_mul_le_mul_right ?_ hD
    have e1 : Q * (A * B - (T * k) ^ 2) * ((1 - k ^ 2) * (1 - T ^ 2)) =
        2 * k * (A * B - T ^ 2 * k ^ 2) * (1 - T ^ 2) := by
      linear_combination ((A * B - T ^ 2 * k ^ 2) * (1 - T ^ 2)) * hQ2
    have e2 : T * k * (A + B) * ((1 - k ^ 2) * (1 - T ^ 2)) =
        2 * T ^ 2 * k * (1 - A * B) * (1 - k ^ 2) := by
      rw [← hP]
      linear_combination (T * k * (1 - A * B) * (1 - k ^ 2)) * hP2
    rw [e1, e2]
    have e3 : 2 * T ^ 2 * k * (1 - A * B) * (1 - k ^ 2) -
        2 * k * (A * B - T ^ 2 * k ^ 2) * (1 - T ^ 2) =
        2 * k * (T ^ 2 - A * B) * (1 - T * k) * (1 + T * k) := by ring
    have : 0 ≤ 2 * k * (T ^ 2 - A * B) * (1 - T * k) * (1 + T * k) := by
      have := sub_nonneg.2 hAB
      have := sub_pos.2 hTk
      positivity
    linarith
  refine le_of_mul_le_mul_right ?_ hA0
  have e : B * (Q - T * k / A) * A = Q * (A * B) - T * k * B := by field_simp
  have e' : T * k * (1 + Q * (T * k / A)) * A = T * k * A + Q * (T * k) ^ 2 := by
    field_simp
  rw [e, e']
  linarith

/-- **Sharing the extra angle** (proof of Lemma 19.8.1). For `a, b > 0` with `a + b = ϕ` and
`0 < h = θ − ϕ`, `θ < π`, the extra angle splits as `h = d_a + d_b` with
`tan(a/2) tan(d_a/2) ≤ r` and `tan(b/2) tan(d_b/2) ≤ r`, `r = tan(ϕ/4) tan(h/4)`. -/
theorem exists_split {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hθ : a + b + h < π) :
    ∃ da db : ℝ, 0 ≤ da ∧ 0 ≤ db ∧ da + db = h ∧
      tan (a / 2) * tan (da / 2) ≤ tan ((a + b) / 4) * tan (h / 4) ∧
      tan (b / 2) * tan (db / 2) ≤ tan ((a + b) / 4) * tan (h / 4) := by
  have hpi := pi_pos
  set A := tan (a / 2) with hA
  set B := tan (b / 2) with hB
  set T := tan ((a + b) / 4) with hT
  set k := tan (h / 4) with hk
  set Q := tan (h / 2) with hQ
  set r := T * k with hr
  have hA0 : 0 < A := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hB0 : 0 < B := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  obtain ⟨hT0, hT1⟩ := tan_quarter_bounds (x := a + b) (by linarith) (by linarith)
  obtain ⟨hk0, hk1⟩ := tan_quarter_bounds (x := h) hh (by linarith)
  have hQ0 : 0 < Q := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr0 : 0 < r := mul_pos hT0 hk0
  have cpos : ∀ x, 0 ≤ x → x < π / 2 → 0 < cos x := fun x h0 h1 =>
    cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  -- the three tangent relations
  have hAB : A * B ≤ T ^ 2 := by
    have := tan_mul_tan_le (α := a / 2) (β := b / 2) (by linarith) (by linarith) (by linarith)
    rwa [show (a / 2 + b / 2) / 2 = (a + b) / 4 by ring] at this
  have hP := tan_add_of_cos_pos (x := a / 2) (y := b / 2) (cpos _ (by linarith) (by linarith))
    (cpos _ (by linarith) (by linarith)) (cpos _ (by linarith) (by linarith))
  have hP2 := tan_add_of_cos_pos (x := (a + b) / 4) (y := (a + b) / 4)
    (cpos _ (by linarith) (by linarith)) (cpos _ (by linarith) (by linarith))
    (cpos _ (by linarith) (by linarith))
  have hQ2 := tan_add_of_cos_pos (x := h / 4) (y := h / 4) (cpos _ (by linarith) (by linarith))
    (cpos _ (by linarith) (by linarith)) (cpos _ (by linarith) (by linarith))
  rw [show a / 2 + b / 2 = (a + b) / 4 + (a + b) / 4 by ring] at hP
  rw [show h / 4 + h / 4 = h / 2 by ring] at hQ2
  set P := tan ((a + b) / 4 + (a + b) / 4) with hPdef
  -- the allocation
  set X := min (r / A) Q with hX
  have hX0 : 0 ≤ X := le_min (div_nonneg hr0.le hA0.le) hQ0.le
  have hXQ : X ≤ Q := min_le_right _ _
  have hXr : X ≤ r / A := min_le_left _ _
  have hh2 : arctan Q = h / 2 := by
    rw [hQ]; exact arctan_tan (by linarith) (by linarith)
  refine ⟨2 * arctan X, h - 2 * arctan X, by linarith [arctan_nonneg.2 hX0], ?_, by ring, ?_, ?_⟩
  · have := arctan_strictMono.monotone hXQ
    linarith
  · rw [show 2 * arctan X / 2 = arctan X by ring, tan_arctan]
    calc A * X ≤ A * (r / A) := mul_le_mul_of_nonneg_left hXr hA0.le
      _ = r := by field_simp
  · rcases eq_or_lt_of_le hXQ with hXQ' | hXQ'
    · rw [hXQ', hh2, show (h - 2 * (h / 2)) / 2 = 0 by ring, tan_zero, mul_zero]
      exact hr0.le
    · -- `X = r/A < Q`
      have hXeq : X = r / A := by
        rcases min_choice (r / A) Q with h' | h'
        · exact h'
        · exact absurd h' (ne_of_lt hXQ')
      have harc : arctan X < h / 2 := by rw [← hh2]; exact arctan_strictMono hXQ'
      have harc0 : 0 ≤ arctan X := arctan_nonneg.2 hX0
      rw [show (h - 2 * arctan X) / 2 = h / 2 - arctan X by ring]
      have hsub := tan_sub_of_cos_pos (x := h / 2) (y := arctan X)
        (cpos _ (by linarith) (by linarith)) (cos_arctan_pos X)
        (cpos _ (by linarith) (by linarith))
      rw [tan_arctan] at hsub
      have h1QX : 0 < 1 + Q * X := by positivity
      have hval : tan (h / 2 - arctan X) = (Q - X) / (1 + Q * X) := by
        rw [eq_div_iff h1QX.ne']; exact hsub
      rw [hval, mul_div_assoc', div_le_iff₀ h1QX, hXeq]
      exact split_final hA0 hB0 hT0 hT1 hk0 hk1 hAB hP hP2 hQ2

/-! ## Lemma 19.8.1 -/

/-- The one-wall estimate: if `D_p(n(0)) ≤ 1` and `D_p(n(a + d)) ≤ 1` with `0 < a`, `0 ≤ d`,
`a + d < π`, then `D_p(n(a)) ≤ fac(tan(a/2) tan(d/2))`. -/
theorem wb_one_wall_pos {S : Set ℝ²} {p : ℝ²} {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (had : a + d < π) (h0 : WB S p 0 1) (h1 : WB S p (a + d) 1) :
    WB S p a (fac (tan (a / 2) * tan (d / 2))) := by
  have := WB.interp (a := 0) (x := a) (b := a + d) ha.le (by linarith) (by linarith)
    (by linarith) h0 h1
  convert this using 1
  rw [← ratio_eq_fac (α := a / 2) (δ := d / 2) (by linarith) (by linarith) (by linarith)
    (by linarith)]
  congr 1
  · rw [show 2 * (a / 2) = a - 0 by ring, show 2 * (d / 2) = a + d - a by ring]; ring
  · rw [show 2 * (a / 2) + 2 * (d / 2) = a + d - 0 by ring]

theorem wb_one_wall_neg {S : Set ℝ²} {p : ℝ²} {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hbd : b + d < π) (h0 : WB S p 0 1) (h1 : WB S p (-(b + d)) 1) :
    WB S p (-b) (fac (tan (b / 2) * tan (d / 2))) := by
  have := WB.interp (a := -(b + d)) (x := -b) (b := 0) (by linarith) (by linarith) (by linarith)
    (by linarith) h1 h0
  convert this using 1
  rw [← ratio_eq_fac (α := b / 2) (δ := d / 2) (by linarith) (by linarith) (by linarith)
    (by linarith)]
  congr 1
  · rw [show 2 * (b / 2) = 0 - -b by ring, show 2 * (d / 2) = -b - -(b + d) by ring]; ring
  · rw [show 2 * (b / 2) + 2 * (d / 2) = 0 - -(b + d) by ring]

/-- The core of Lemma 19.8.1: for `S ∈ S_I(θ)`, `p ∈ S` and `a, b ≥ 0` with `a + b = ϕ`,
`D_p(n(a)) ≤ L(ϕ, θ)` or `D_p(n(−b)) ≤ L(ϕ, θ)`. -/
theorem wb_L {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) {S : Set ℝ²}
    (hS : S ∈ classI θ) {p : ℝ²} (hp : p ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = ϕ) : WB S p a (Lfac ϕ θ) ∨ WB S p (-b) (Lfac ϕ θ) := by
  obtain ⟨hc, hP, hfit⟩ := hS
  have hS0 := wb_zero hP hp
  have hL1 := one_le_Lfac h0 h1 h2
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (h0.trans h1) h2).ne'
  rcases ha.lt_or_eq with ha' | ha'
  swap
  · left; rw [← ha']; exact hS0.mono hL1
  rcases hb.lt_or_eq with hb' | hb'
  swap
  · right; rw [← hb', neg_zero]; exact hS0.mono hL1
  obtain ⟨da, db, hda, hdb, hsum, hA, hB⟩ :=
    exists_split ha' hb' (sub_pos.2 h1) (by linarith : a + b + (θ - ϕ) < π)
  rw [hab] at hA hB
  have hfac := Lfac_eq_fac h0 h1 h2
  obtain ⟨T0, T1⟩ := tan_quarter_bounds h0 (h1.trans h2)
  obtain ⟨k0, k1⟩ := tan_quarter_bounds (sub_pos.2 h1) (by linarith)
  have hr1 : tan (ϕ / 4) * tan ((θ - ϕ) / 4) < 1 := by nlinarith
  have hne : S.Nonempty := ⟨p, hp⟩
  have ht' : b + db ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
  have hcrit := (exists_subset_hallAt_iff_wb hsθ hc hne).1 (hfit _ ht') p hp
  rw [show θ - (b + db) = a + da by linarith] at hcrit
  rcases hcrit with h | h
  · left
    refine (wb_one_wall_pos ha' hda (by linarith) hS0 h).mono ?_
    rw [hfac]; exact fac_mono hA hr1
  · right
    refine (wb_one_wall_neg hb' hdb (by linarith) hS0 h).mono ?_
    rw [hfac]; exact fac_mono hB hr1

theorem wb_smul {S : Set ℝ²} {p : ℝ²} {γ L : ℝ} (hL : 0 < L) (h : WB S p γ L) :
    WB (L⁻¹ • S) (L⁻¹ • p) γ 1 := by
  rintro _ ⟨r, hr, rfl⟩
  have := h r hr
  simp only
  rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, inv_mul_le_iff₀ hL, mul_one]
  exact this

/-- **Lemma 19.8.1** (angle comparison), the membership: for `0 < ϕ < θ < π` and
`S ∈ S_I(θ)`, `L(ϕ, θ)⁻¹ S ∈ S_I(ϕ)`. -/
theorem lem1981_mem {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) {S : Set ℝ²}
    (hS : S ∈ classI θ) : (Lfac ϕ θ)⁻¹ • S ∈ classI ϕ := by
  set L := Lfac ϕ θ with hLdef
  have hL1 : 1 ≤ L := one_le_Lfac h0 h1 h2
  have hL0 : 0 < L := by linarith
  have hc := hS.1
  have hP := hS.2.1
  have hc' : IsCompact (L⁻¹ • S) := by
    rw [← Set.image_smul]; exact hc.image (continuous_const_smul _)
  refine ⟨hc', ?_, fun t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := hP hp
    simp only [Hstrip, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at this ⊢
    have hi : 0 < L⁻¹ := inv_pos.2 hL0
    have hi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
    constructor
    · exact mul_nonneg hi.le this.1
    · nlinarith
  rcases S.eq_empty_or_nonempty with hSe | hne
  · exact ⟨0, by rw [hSe, Set.smul_set_empty]; exact empty_subset _⟩
  have hsϕ : sin ϕ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (h1.trans h2)).ne'
  rw [exists_subset_hallAt_iff_wb hsϕ hc' (hne.smul_set)]
  rintro _ ⟨p, hp, rfl⟩
  rcases wb_L h0 h1 h2 hS hp (a := ϕ - t) (b := t) (by linarith [ht.2]) ht.1 (by ring) with
    h | h
  · exact Or.inl (wb_smul hL0 h)
  · exact Or.inr (wb_smul hL0 h)

/-- **Lemma 19.8.1** (angle comparison): `µ*_I(θ) ≤ L(ϕ, θ)² µ*_I(ϕ)` for `0 < ϕ < θ < π`. -/
theorem lem1981 {ϕ θ : ℝ} (h0 : 0 < ϕ) (h1 : ϕ < θ) (h2 : θ < π) :
    muI θ ≤ ENNReal.ofReal (Lfac ϕ θ ^ 2) * muI ϕ := by
  set L := Lfac ϕ θ with hLdef
  have hL0 : 0 < L := Lfac_pos h0 h1 h2
  refine iSup₂_le fun S hS => ?_
  have hmem := lem1981_mem h0 h1 h2 hS
  have hvol : volume (L⁻¹ • S) = ENNReal.ofReal ((L ^ 2)⁻¹) * volume S := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, inv_pow, abs_of_pos (by positivity)]
  have hS' : volume S = ENNReal.ofReal (L ^ 2) * volume (L⁻¹ • S) := by
    rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hS']
  gcongr
  exact volume_le_muI hmem

end AngledSofa.Obtuse.PatternI
