import SofaProof.Obtuse.PatternI.W2092Lim

/-!
# The strict reverse inequality for `G_θ` (Lemma 20.9.2, last sentence): reduction

The printed proof of the last sentence of **Lemma 20.9.2** has two steps.

1. *Location of the apex.* Each apex `q(u)`, `u ∈ [0, θ]`, lies in the closure of the swept
   niche above the floor. By (N1) and Lemmas 13.3.2 and 13.3.3, that closure lies in the
   rectangle `[x₀ − ℓ, x₀ + ℓ] × [0, 1)`. The top edge of `G_θ` is
   `[(x₀ − ℓ, 1), (x₀ + ℓ, 1)]` and its floor is `[(x₀ − 2ℓ, 0), (x₀ + 2ℓ, 0)]`. Only the strict
   inequalities `x₀ − 2ℓ < x₀ − ℓ` and `x₀ + ℓ < x₀ + 2ℓ` matter below.
2. *Supports.* Every point of that rectangle lies in the interior of the trapezoid spanned by
   the top edge and the wider floor, or in the relative interior of the floor. The floor
   normal is outside `J`, so no such point attains a support with normal in `J`.

Step 1 is the geometric input on the explicit sofa, isolated as `ApexRect2092`. Step 2 is
proved here (`gReverse2092_of`): for `ν ∈ J`, each such point is strictly below the larger of
the support values at the four corners of the trapezoid.

## Main statements

* `ApexRect2092`: the location of the apices and the corners of `G_θ` (named step).
* `inner_lt_max_corners`: the support comparison of step 2.
* `gReverse2092_of`: `GReverse2092` from `ApexRect2092`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- **Location of the apices of `G_θ`** (proof of Lemma 20.9.2, last paragraph). This uses the
height argument of Section 16.5.1 (the swept niche), (N1) of Definition 13.3.4, Lemma 13.3.2
(half-width) and Lemma 13.3.3 (the cap).

For `π/2 < θ ≤ θc` there are abscissae `a < b` and `c < d` with the following properties. The
floor vertices `(a, 0) = c_β(θ)` and `(d, 0) = c_α(0)`, and the ends `(b, 1) = c_β(0)` and
`(c, 1) = c_α(θ)` of the top edge, belong to `G_θ`. Every inner corner `q(u) = q_{G_θ}(u)`,
`u ∈ [0, θ]`, lies in `[b, c] × [0, 1)`. In the printed notation `a = x₀ − 2ℓ`, `b = x₀ − ℓ`,
`c = x₀ + ℓ` and `d = x₀ + 2ℓ`. -/
def ApexRect2092 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ a b c d : ℝ, a < b ∧ c < d ∧
    !₂[a, 0] ∈ Gobtuse θ ∧ !₂[d, 0] ∈ Gobtuse θ ∧
    !₂[b, 1] ∈ Gobtuse θ ∧ !₂[c, 1] ∈ Gobtuse θ ∧
    ∀ w ∈ Icc 0 θ, b ≤ innerC θ (Gobtuse θ) w 0 ∧ innerC θ (Gobtuse θ) w 0 ≤ c ∧
      0 ≤ innerC θ (Gobtuse θ) w 1 ∧ innerC θ (Gobtuse θ) w 1 < 1

/-- For `θ < π` the floor normal `u_{−π/2}` is not in `J`: no `ν ∈ J` has `cos ν = 0` and
`sin ν ≤ 0`. -/
theorem cos_ne_zero_of_mem_Jθ {θ ν : ℝ} (hπ : θ < π) (hν : ν ∈ Jθ θ) (hs : sin ν ≤ 0) :
    cos ν ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  obtain ⟨h1, h2⟩ := hν
  have hp := pi_pos
  have hk1 : (-1 : ℝ) < k := by
    by_contra h; rw [not_lt] at h
    have : (2 * (k : ℝ) + 1) * π / 2 ≤ -π / 2 := by nlinarith
    linarith
  have hk2 : (k : ℝ) < 1 := by
    by_contra h; rw [not_lt] at h
    have : 3 * π / 2 ≤ (2 * (k : ℝ) + 1) * π / 2 := by nlinarith
    linarith
  have hk0 : k = 0 := by
    have a : (-1 : ℤ) < k := by exact_mod_cast hk1
    have b : k < 1 := by exact_mod_cast hk2
    omega
  subst hk0
  rw [hk] at hs
  norm_num at hs

theorem inner_mk_u (a b ν : ℝ) : ⟪!₂[a, b], u ν⟫ = a * cos ν + b * sin ν := by
  simp [inner_eq, u_coord_zero, u_coord_one]

/-- Step 2 of the proof: let `a < b` and `c < d`. A point `z` of `[b, c] × [0, 1)` is strictly
below the larger of the values at the four corners `(a, 0)`, `(d, 0)`, `(b, 1)`, `(c, 1)`, in
every direction `u_ν` with `ν ∈ J`. -/
theorem inner_lt_max_corners {θ ν a b c d : ℝ} (hπ : θ < π) (hν : ν ∈ Jθ θ) (hab : a < b)
    (hcd : c < d) {z : ℝ²} (h0 : b ≤ z 0) (h1 : z 0 ≤ c) (h2 : 0 ≤ z 1) (h3 : z 1 < 1) :
    ∃ e ∈ ({!₂[a, 0], !₂[d, 0], !₂[b, 1], !₂[c, 1]} : Set ℝ²), ⟪z, u ν⟫ < ⟪e, u ν⟫ := by
  have hz : ⟪z, u ν⟫ = z 0 * cos ν + z 1 * sin ν := by
    simp [inner_eq, u_coord_zero, u_coord_one]
  rw [hz]
  rcases le_or_gt (sin ν) 0 with hs | hs
  · have hc := cos_ne_zero_of_mem_Jθ hπ hν hs
    have hzs : z 1 * sin ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 hs
    rcases hc.lt_or_gt with hc | hc
    · refine ⟨!₂[a, 0], by simp, ?_⟩
      rw [inner_mk_u]; nlinarith
    · refine ⟨!₂[d, 0], by simp, ?_⟩
      rw [inner_mk_u]; nlinarith
  · have hzs : z 1 * sin ν < sin ν := by nlinarith
    rcases le_or_gt (cos ν) 0 with hc | hc
    · refine ⟨!₂[b, 1], by simp, ?_⟩
      rw [inner_mk_u]; nlinarith
    · refine ⟨!₂[c, 1], by simp, ?_⟩
      rw [inner_mk_u]; nlinarith

/-- **Lemma 20.9.2**, last sentence (`GReverse2092`): the strict reverse inequality
`q_{G_θ}(u) · u_ν < h_{G_θ}(ν)` for all `u ∈ [0, θ]` and `ν ∈ J`, from `ApexRect2092`. -/
theorem gReverse2092_of (hA : ApexRect2092) : GReverse2092 := by
  intro θ h0 hc w hw ν hν
  have hπ : θ < π := lt_of_le_of_lt hc (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  obtain ⟨a, b, c, d, hab, hcd, c1, c2, c3, c4, hq⟩ := hA θ h0 hc
  obtain ⟨a0, a1, b0, b1⟩ := hq w hw
  have hGc : IsCompact (Gobtuse θ) := (gobtuseMem θ h0 hc).1
  obtain ⟨e, he, hlt⟩ := inner_lt_max_corners hπ hν hab hcd a0 a1 b0 b1
  have heG : e ∈ Gobtuse θ := by
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  exact hlt.trans_le (le_supportFn hGc heG ν)

end AngledSofa.Obtuse.PatternI
