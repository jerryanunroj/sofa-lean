import SofaProof.Paper.Ch07_L721
import SofaProof.Paper.Ch07_L712
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lemma 7.2.2 (Transfer of length), as printed

Write `G_l = (g⁻ − τ)/s`, `G_r = (g⁺ − τ)/s` (`lem722_Gl`, `lem722_Gr`), `s = sin θ`,
`τ = tan(θ/2)`, `T = tan(δ/2)`, `Λ(x) = max(|x|, (1 + |x|)/2)` (`lem722_Lam`), `x^± = max(±x, 0)`,
and `b* = f⁺(t) − τ + T` (`lem722_bstar`), the endpoint of the interval protected by the next
`α`-wall.

**Lemma 7.2.2** (Transfer of length). Under the hypotheses of Lemma 7.2.1, let `X` be a measurable
part of the ray avoiding the available neighboring wedges. Let `0 ≤ m ≤ σ = σ_K({α(t)})` and
`m ≤ H¹(X) + e` for some `e ≥ 0`. For polygons of bounded diameter the following estimates are
uniform as `δ → 0`.
(i) If the next neighbor is available and `b* ≤ 0`, then `m ≤ δ G_r⁻ + e + O(δ²)`.
(ii) With both neighbors available, `m ≤ δ Λ(G_r) + e + O(δ²)`. If also `b* ≥ ℓ⁺`, one may
replace `Λ(G_r)` by `Λ(G_l⁺)`.

## Form of the statements

The uniformity is stated explicitly. For every `θ ∈ (0, π)` and `D` there are constants `C` and
`δ₀ > 0` (depending only on `θ` and `D`) such that the bound with error `C δ²` holds for every
compact nonempty `K` with `diam K ≤ D`, every `t`, every `δ ∈ (0, δ₀)` and all `X`, `m`, `e` as in
the lemma. Here:

* As in `Ch07_L721`, "a polygon whose normal arcs from `t` to the neighbor `t ± δ` carry no edge
  normal" is stated as `σ_K(open arc) = 0` for the two arcs. This covers every polygon and needs
  no convexity.
* The ray is `{p(λ) = q(t) − λ v_α : λ ≥ 0}` (`rayPt`). "`X` avoids the wedge `W_K(u)`" is
  `Disjoint X (wedgeS θ K u)`, and `H¹` is the one-dimensional Hausdorff measure `μH[1]` on `ℝ²`.
  The measurability of `X` is not needed and not assumed.
* `σ_K({α(t)})` is `edgeLength K (α(t))` (equal by `Sofa.sigmaK_singleton`).
* `0 ≤ m` is not needed and not assumed. In (i), `m ≤ σ` is not needed either.

## Proof (as printed)

By Lemma 7.2.1, avoiding the next wedge requires `λ ≤ max(b*, ℓ⁺)`, and `ℓ⁺ = −δ G_r + O(δ²)` by
Lemma 7.1.2 (`lem722_ell_le`). This proves (i). With both neighbors, a surviving point lies in the
union of the two initial segments of length `L = max(0, ℓ⁻, ℓ⁺) ≤ δ|G_r| + O(δ²)` or between the
two `α`-walls, `f⁻ − τ − T ≤ λ ≤ b*`, an interval of length `(2T − σ)⁺`, since `f⁻ = f⁺ + σ`
(`lem722_armFm_eq`). Hence `m ≤ L + (2T − m)⁺ + e ≤ L + (δ − m)⁺ + e + O(δ²)`, and inverting
`x ↦ x − (δ − x)⁺` gives the bound (`lem722_core`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Notation of Section 7.2 -/

/-- `Λ(x) = max(|x|, (1 + |x|)/2)`. -/
def lem722_Lam (x : ℝ) : ℝ := max |x| ((1 + |x|) / 2)

/-- `G_r = (g⁺ − τ)/s`. -/
def lem722_Gr (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := (armGp θ K t - tan (θ / 2)) / sin θ

/-- `G_l = (g⁻ − τ)/s`. -/
def lem722_Gl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := (armGm θ K t - tan (θ / 2)) / sin θ

/-- `b* = f⁺(t) − τ + T`. -/
def lem722_bstar (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := armFp θ K t - tan (θ / 2) + tan (δ / 2)

/-- The radius `min(θ/2, (π − θ)/2)` that keeps `θ ± δ` away from `0` and `π`. -/
def lem722_r (θ : ℝ) : ℝ := min (θ / 2) ((π - θ) / 2)

/-- The error constant of `ℓ^±` for `|τ − g| ≤ B`. -/
def lem722_C (θ B : ℝ) : ℝ := (1 / 2 + 2 * B) / (2 / π * lem722_r θ * sin θ)

/-! ## Elementary estimates -/

theorem lem722_sin_ge {r x : ℝ} (hr : 0 ≤ r) (h1 : r ≤ x) (h2 : x ≤ π - r) :
    2 / π * r ≤ sin x := by
  have hpi := pi_pos
  rcases le_total x (π / 2) with h | h
  · calc 2 / π * r ≤ 2 / π * x := by gcongr
      _ ≤ sin x := mul_le_sin (by linarith) h
  · rw [← sin_pi_sub]
    calc 2 / π * r ≤ 2 / π * (π - x) := by gcongr; linarith
      _ ≤ sin (π - x) := mul_le_sin (by linarith) (by linarith)

theorem lem722_r_pos (hθ0 : 0 < θ) (hθπ : θ < π) : 0 < lem722_r θ :=
  lt_min (by linarith) (by linarith)

/-- `ℓ = (1 − cos d + sin d · x)/sin(θ + d) ≤ d x / s + C d²` for `|d| ≤ min(1, r)`, `|x| ≤ B`. -/
theorem lem722_ell_le (hθ0 : 0 < θ) (hθπ : θ < π) {B d x : ℝ} (hB : |x| ≤ B)
    (hd1 : |d| ≤ 1) (hdr : |d| ≤ lem722_r θ) :
    (1 - cos d + sin d * x) / sin (θ + d) ≤ d * x / sin θ + lem722_C θ B * d ^ 2 := by
  have hpi := pi_pos
  have hr0 := lem722_r_pos hθ0 hθπ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hdd := abs_le.1 hdr
  have hrθ : lem722_r θ ≤ θ / 2 := min_le_left _ _
  have hrπ : lem722_r θ ≤ (π - θ) / 2 := min_le_right _ _
  have hD : 2 / π * lem722_r θ ≤ sin (θ + d) :=
    lem722_sin_ge hr0.le (by linarith) (by linarith)
  have hm0 : 0 < 2 / π * lem722_r θ := by positivity
  have hD0 : 0 < sin (θ + d) := hm0.trans_le hD
  have hc1 : 1 - d ^ 2 / 2 ≤ cos d := one_sub_sq_div_two_le_cos
  have hc2 : cos d ≤ 1 := cos_le_one d
  have hd2 : |d| ^ 2 = d ^ 2 := sq_abs d
  have hsin : |sin d - d| ≤ d ^ 2 := by
    have h := abs_sub_sin_le d
    rw [abs_sub_comm] at h
    have h3 : |d| ^ 3 ≤ |d| ^ 2 := by
      have := abs_nonneg d
      nlinarith [pow_le_pow_left₀ (abs_nonneg d) hd1 2]
    nlinarith
  have hlip : |sin θ - sin (θ + d)| ≤ |d| := by
    have := abs_sin_sub_sin_le θ (θ + d)
    rwa [show θ - (θ + d) = -d by ring, abs_neg] at this
  have hnum : (1 - cos d + sin d * x) * sin θ - sin (θ + d) * (d * x) ≤
      (1 / 2 + 2 * B) * d ^ 2 := by
    have e : (1 - cos d + sin d * x) * sin θ - sin (θ + d) * (d * x) =
        (1 - cos d) * sin θ + x * (sin θ * (sin d - d) + d * (sin θ - sin (θ + d))) := by ring
    rw [e]
    have h1 : (1 - cos d) * sin θ ≤ d ^ 2 / 2 := by nlinarith
    have h2 : |x * (sin θ * (sin d - d) + d * (sin θ - sin (θ + d)))| ≤ B * (2 * d ^ 2) := by
      rw [abs_mul]
      refine mul_le_mul hB ?_ (abs_nonneg _) hB0
      calc |sin θ * (sin d - d) + d * (sin θ - sin (θ + d))|
          ≤ |sin θ * (sin d - d)| + |d * (sin θ - sin (θ + d))| := abs_add_le _ _
        _ ≤ 1 * d ^ 2 + |d| * |d| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (abs_sin_le_one θ) hsin (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hlip (abs_nonneg _))
        _ = 2 * d ^ 2 := by rw [← sq, hd2]; ring
    have h3 := (abs_le.1 h2).2
    nlinarith
  have key : (1 - cos d + sin d * x) / sin (θ + d) - d * x / sin θ ≤ lem722_C θ B * d ^ 2 := by
    rw [div_sub_div _ _ hD0.ne' hs.ne']
    calc ((1 - cos d + sin d * x) * sin θ - sin (θ + d) * (d * x)) / (sin (θ + d) * sin θ)
        ≤ (1 / 2 + 2 * B) * d ^ 2 / (sin (θ + d) * sin θ) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (1 / 2 + 2 * B) * d ^ 2 / (2 / π * lem722_r θ * sin θ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hD hs.le)
      _ = lem722_C θ B * d ^ 2 := by unfold lem722_C; ring
  linarith

/-- `2 tan(δ/2) ≤ δ + δ²/2` for `0 ≤ δ ≤ 1`. -/
theorem lem722_tan_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : 2 * tan (δ / 2) ≤ δ + δ ^ 2 / 2 := by
  set h := δ / 2 with hh
  have hh0 : 0 ≤ h := by linarith
  have hh1 : h ≤ 1 / 2 := by linarith
  have hc : 1 - h ^ 2 / 2 ≤ cos h := one_sub_sq_div_two_le_cos
  have hcpos : 0 < cos h := by nlinarith
  have hs : sin h ≤ h := sin_le hh0
  have htan : tan h ≤ h + h ^ 2 := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ hcpos]
    have h2 : (h + h ^ 2) * (1 - h ^ 2 / 2) ≤ (h + h ^ 2) * cos h :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h3 : (h + h ^ 2) * (1 - h ^ 2 / 2) - h = h * h * (1 - h / 2 - h ^ 2 / 2) := by ring
    have h4 : 0 ≤ h * h * (1 - h / 2 - h ^ 2 / 2) :=
      mul_nonneg (mul_nonneg hh0 hh0) (by nlinarith)
    linarith
  have : δ = 2 * h := by rw [hh]; ring
  rw [this]
  nlinarith

/-- Inverting `x ↦ x − (δ − x)⁺`. -/
theorem lem722_inv {m δ y : ℝ} (h : m - max (δ - m) 0 ≤ y) : m ≤ max y ((y + δ) / 2) := by
  rcases le_total δ m with hm | hm
  · rw [max_eq_right (by linarith)] at h
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_left (by linarith)] at h
    exact le_max_of_le_right (by linarith)

theorem lem722_Lam_bound {δ z c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) :
    max (δ * |z| + c) ((δ * |z| + c + δ) / 2) ≤ δ * lem722_Lam z + c := by
  unfold lem722_Lam
  rw [mul_max_of_nonneg _ _ hδ]
  refine max_le ?_ ?_
  · linarith [le_max_left (δ * |z|) (δ * ((1 + |z|) / 2))]
  · have := le_max_right (δ * |z|) (δ * ((1 + |z|) / 2))
    nlinarith

/-- The final step of the proof of (ii): from `m ≤ L + (2T − σ)⁺ + e` with `m ≤ σ` and
`L ≤ δ|z| + C_ℓ δ²` to `m ≤ δ Λ(z) + e + (C_ℓ + 1/2) δ²`. -/
theorem lem722_core {m e δ L σ T z Cl : ℝ} (hδ : 0 ≤ δ) (hm : m ≤ σ) (he : 0 ≤ e)
    (hT : 2 * T ≤ δ + δ ^ 2 / 2) (hCl : 0 ≤ Cl) (hL : m ≤ L + max (2 * T - σ) 0 + e)
    (hLz : L ≤ δ * |z| + Cl * δ ^ 2) : m ≤ δ * lem722_Lam z + e + (Cl + 1 / 2) * δ ^ 2 := by
  have h1 : max (2 * T - σ) 0 ≤ max (δ - m) 0 + δ ^ 2 / 2 := by
    refine max_le ?_ ?_
    · linarith [le_max_left (δ - m) 0]
    · have := le_max_right (δ - m) 0; positivity
  have h2 : m - max (δ - m) 0 ≤ δ * |z| + (e + (Cl + 1 / 2) * δ ^ 2) := by linarith
  have hc : 0 ≤ e + (Cl + 1 / 2) * δ ^ 2 := by positivity
  have h3 := (lem722_inv h2).trans (lem722_Lam_bound hδ hc)
  linarith

/-! ## Arms and the ray -/

/-- `f⁻ = f⁺ + σ_K({α(t)})`. -/
theorem lem722_armFm_eq (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armFm θ K t = armFp θ K t + edgeLength K (al θ t) := by
  have h := vtxP_sub_vtxM K (al θ t)
  have e : armFm θ K t - armFp θ K t = ⟪vtxP K (al θ t) - vtxM K (al θ t), v (al θ t)⟫ := by
    rw [Acute.armFm, Acute.armFp, ← inner_sub_left]; congr 1; abel
  rw [h, real_inner_smul_left, inner_v_v, mul_one] at e
  linarith

/-- `g⁻ ≤ g⁺`, since `g⁺ − g⁻ = σ_K({β(t)})`. -/
theorem lem722_armGm_le (hK : IsCompact K) (hne : K.Nonempty) (θ t : ℝ) :
    armGm θ K t ≤ armGp θ K t := by
  have h := vtxP_sub_vtxM K (be t)
  have e : armGp θ K t - armGm θ K t = ⟪vtxP K (be t) - vtxM K (be t), v (be t)⟫ := by
    rw [Acute.armGp, Acute.armGm, ← inner_sub_left]; congr 1; abel
  rw [h, real_inner_smul_left, inner_v_v, mul_one] at e
  linarith [edgeLength_nonneg hK hne (be t)]

theorem lem722_isometry (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Isometry (rayPt θ K t) := by
  refine Isometry.of_dist_eq fun a b => ?_
  have hv : ‖v (al θ t)‖ = 1 := by rw [← u_add_pi_div_two, norm_u]
  rw [dist_eq_norm, dist_eq_norm, rayPt, rayPt,
    show innerC θ K t - a • v (al θ t) - (innerC θ K t - b • v (al θ t)) = (b - a) • v (al θ t)
      by rw [sub_smul]; abel, norm_smul, hv, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm]

/-- `H¹(X) ≤ |{λ ≥ 0 : p(λ) ∈ X}|` for `X` on the ray. -/
theorem lem722_hausdorff_le (θ : ℝ) (K : Set ℝ²) (t : ℝ) {X : Set ℝ²}
    (hX : X ⊆ rayPt θ K t '' Ici 0) :
    μH[1] X ≤ volume {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} := by
  have hsub : X ⊆ rayPt θ K t '' {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := hX hp
    exact ⟨l, ⟨hl, hp⟩, rfl⟩
  calc μH[1] X ≤ μH[1] (rayPt θ K t '' {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X}) := measure_mono hsub
    _ = μH[1] {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} :=
      (lem722_isometry θ K t).hausdorffMeasure_image (Or.inl zero_le_one) _
    _ = volume {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} := by rw [hausdorffMeasure_real]

/-- A point outside the wedge `W_K(u)` lies in `H^b(u) ∪ H^d(u)`. -/
theorem lem722_mem_of_not_wedge {p : ℝ²} {w : ℝ} (h : p ∉ wedgeS θ K w) :
    p ∈ Hb θ K w ∨ p ∈ Hd K w := by
  simp only [wedgeS, mem_inter_iff, hpLt, mem_ofPred_eq, not_and_or, not_lt] at h
  exact h

/-- From `m ≤ H¹(X) + e` and `{λ : p(λ) ∈ X} ⊆ A ∪ B` to a real bound. -/
theorem lem722_measure {X : Set ℝ²} {t m e a₁ b₁ a₂ b₂ : ℝ} (hX : X ⊆ rayPt θ K t '' Ici 0)
    (hsub : {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} ⊆ Icc a₁ b₁ ∪ Icc a₂ b₂)
    (he : 0 ≤ e) (hm : ENNReal.ofReal m ≤ μH[1] X + ENNReal.ofReal e) :
    m ≤ max (b₁ - a₁) 0 + max (b₂ - a₂) 0 + e := by
  have h1 := (lem722_hausdorff_le θ K t hX).trans ((measure_mono hsub).trans
    (measure_union_le _ _))
  rw [Real.volume_Icc, Real.volume_Icc] at h1
  have h2 : ENNReal.ofReal m ≤ ENNReal.ofReal (max (b₁ - a₁) 0 + max (b₂ - a₂) 0 + e) := by
    refine hm.trans ?_
    rw [ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    refine h1.trans (add_le_add ?_ ?_) <;> exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-! ## The uniform constants -/

/-- The bound `B = τ + D⁺/s` on `|τ − g^±|`. -/
def lem722_B (θ D : ℝ) : ℝ := tan (θ / 2) + max D 0 / sin θ

theorem lem722_abs_le (hθ0 : 0 < θ) (hθπ : θ < π)
    {D : ℝ} (hD : Metric.diam K ≤ D) {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ Metric.diam K / sin θ) :
    |tan (θ / 2) - g| ≤ lem722_B θ D := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hτ : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hg' : g ≤ max D 0 / sin θ :=
    hg.trans (div_le_div_of_nonneg_right (hD.trans (le_max_left _ _)) hs.le)
  have h0 : 0 ≤ max D 0 / sin θ := div_nonneg (le_max_right _ _) hs.le
  unfold lem722_B
  rw [abs_le]
  constructor <;> linarith

/-- `ℓ⁺ ≤ −δ G_r + C δ²`. -/
theorem lem722_ellP_le (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty)
    {D : ℝ} (hD : Metric.diam K ≤ D) {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ lem722_r θ) :
    ellP θ K t δ ≤ -(δ * lem722_Gr θ K t) + lem722_C θ (lem722_B θ D) * δ ^ 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hg := (lem712 hs hK hne t).2.2.1
  have hB := lem722_abs_le hθ0 hθπ hD hg.1 hg.2
  have h := lem722_ell_le hθ0 hθπ hB (d := δ) (by rwa [abs_of_nonneg hδ0])
    (by rwa [abs_of_nonneg hδ0])
  have e : δ * (tan (θ / 2) - armGp θ K t) / sin θ = -(δ * lem722_Gr θ K t) := by
    unfold lem722_Gr; field_simp; ring
  rw [ellP]; linarith

/-- `ℓ⁻ ≤ δ G_l + C δ²`. -/
theorem lem722_ellM_le (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty)
    {D : ℝ} (hD : Metric.diam K ≤ D) {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ lem722_r θ) :
    ellM θ K t δ ≤ δ * lem722_Gl θ K t + lem722_C θ (lem722_B θ D) * δ ^ 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hg := (lem712 hs hK hne t).2.2.2
  have hB := lem722_abs_le hθ0 hθπ hD hg.1 hg.2
  have h := lem722_ell_le hθ0 hθπ hB (d := -δ) (by rwa [abs_neg, abs_of_nonneg hδ0])
    (by rwa [abs_neg, abs_of_nonneg hδ0])
  have e1 : (1 - cos (-δ) + sin (-δ) * (tan (θ / 2) - armGm θ K t)) / sin (θ + -δ) =
      ellM θ K t δ := by
    rw [ellM, cos_neg, sin_neg, ← sub_eq_add_neg]; congr 1; ring
  have e2 : -δ * (tan (θ / 2) - armGm θ K t) / sin θ = δ * lem722_Gl θ K t := by
    unfold lem722_Gl; field_simp; ring
  rw [e1, e2, neg_sq] at h
  exact h

/-! ## Lemma 7.2.2 -/

/-- **Lemma 7.2.2(i).** Uniformly for compact `K` with `diam K ≤ D`: if the next neighbor
`t + δ` is available (no edge normal in the open arcs from `α(t)`, `β(t)` to `α(t + δ)`,
`β(t + δ)`), `X` is a part of the ray avoiding `W_K(t + δ)`, `m ≤ H¹(X) + e` with `e ≥ 0`, and
`b* ≤ 0`, then `m ≤ δ G_r⁻ + e + C δ²`. Valid for every `0 < θ < π`. -/
theorem lem722_i (hθ0 : 0 < θ) (hθπ : θ < π) (D : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ (K : Set ℝ²) (X : Set ℝ²) (t δ m e : ℝ),
      IsCompact K → K.Nonempty → Metric.diam K ≤ D → 0 < δ → δ < δ₀ →
      sigmaK K (Ioo (be t) (be (t + δ))) = 0 → sigmaK K (Ioo (al θ t) (al θ (t + δ))) = 0 →
      X ⊆ rayPt θ K t '' Ici 0 → Disjoint X (wedgeS θ K (t + δ)) →
      0 ≤ e → ENNReal.ofReal m ≤ μH[1] X + ENNReal.ofReal e →
      lem722_bstar θ K t δ ≤ 0 →
      m ≤ δ * max (-lem722_Gr θ K t) 0 + e + C * δ ^ 2 := by
  have hr0 := lem722_r_pos hθ0 hθπ
  refine ⟨lem722_C θ (lem722_B θ D), min 1 (lem722_r θ), lt_min one_pos hr0, ?_⟩
  intro K X t δ m e hK hne hD hδ hδ0 harcβ harcα hX hdisj he hm hb
  have hδ1 : δ ≤ 1 := (hδ0.trans_le (min_le_left _ _)).le
  have hδr : δ ≤ lem722_r θ := (hδ0.trans_le (min_le_right _ _)).le
  have hδπ : δ < π - θ := by
    have := min_le_right (θ / 2) ((π - θ) / 2); rw [lem722_r] at hδr; linarith
  have hδθ : δ < θ := by
    have := min_le_left (θ / 2) ((π - θ) / 2); rw [lem722_r] at hδr; linarith
  have hsub : {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} ⊆
      Icc 0 (max 0 (ellP θ K t δ)) ∪ Icc 0 0 := by
    rintro l ⟨hl, hlX⟩
    refine Or.inl ⟨hl, ?_⟩
    rcases lem722_mem_of_not_wedge (Set.disjoint_left.1 hdisj hlX) with h | h
    · rw [lem721_Hb_next hK hne hθ0 hθπ hδ hδθ harcα] at h
      unfold lem722_bstar at hb
      linarith [le_max_left 0 (ellP θ K t δ)]
    · rw [lem721_Hd_next hK hne hθ0 hθπ hδ hδπ harcβ] at h
      exact h.trans (le_max_right _ _)
  have h1 := lem722_measure hX hsub he hm
  simp only [sub_zero, max_self, add_zero] at h1
  rw [max_eq_left (le_max_left _ _)] at h1
  have hℓ := lem722_ellP_le hθ0 hθπ hK hne hD hδ.le hδ1 hδr (t := t)
  have hC : 0 ≤ lem722_C θ (lem722_B θ D) * δ ^ 2 := by
    unfold lem722_C lem722_B
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hτ : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hpi := pi_pos
    have : 0 ≤ max D 0 / sin θ := div_nonneg (le_max_right _ _) hs.le
    positivity
  have hneg : -(δ * lem722_Gr θ K t) ≤ δ * max (-lem722_Gr θ K t) 0 := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
  have hpos : 0 ≤ δ * max (-lem722_Gr θ K t) 0 :=
    mul_nonneg hδ.le (le_max_right _ _)
  have : max 0 (ellP θ K t δ) ≤ δ * max (-lem722_Gr θ K t) 0 +
      lem722_C θ (lem722_B θ D) * δ ^ 2 := max_le (by linarith) (by linarith)
  linarith

/-- **Lemma 7.2.2(ii).** Uniformly for compact `K` with `diam K ≤ D`: if both neighbors
`t ± δ` are available, `X` is a part of the ray avoiding `W_K(t ± δ)`, `m ≤ σ_K({α(t)})` and
`m ≤ H¹(X) + e` with `e ≥ 0`, then `m ≤ δ Λ(G_r) + e + C δ²`; if also `b* ≥ ℓ⁺`, then
`m ≤ δ Λ(G_l⁺) + e + C δ²`. Valid for every `0 < θ < π`. -/
theorem lem722_ii (hθ0 : 0 < θ) (hθπ : θ < π) (D : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ (K : Set ℝ²) (X : Set ℝ²) (t δ m e : ℝ),
      IsCompact K → K.Nonempty → Metric.diam K ≤ D → 0 < δ → δ < δ₀ →
      sigmaK K (Ioo (be t) (be (t + δ))) = 0 → sigmaK K (Ioo (al θ t) (al θ (t + δ))) = 0 →
      sigmaK K (Ioo (be (t - δ)) (be t)) = 0 → sigmaK K (Ioo (al θ (t - δ)) (al θ t)) = 0 →
      X ⊆ rayPt θ K t '' Ici 0 → Disjoint X (wedgeS θ K (t + δ)) →
      Disjoint X (wedgeS θ K (t - δ)) →
      m ≤ edgeLength K (al θ t) → 0 ≤ e → ENNReal.ofReal m ≤ μH[1] X + ENNReal.ofReal e →
      m ≤ δ * lem722_Lam (lem722_Gr θ K t) + e + C * δ ^ 2 ∧
        (ellP θ K t δ ≤ lem722_bstar θ K t δ →
          m ≤ δ * lem722_Lam (max (lem722_Gl θ K t) 0) + e + C * δ ^ 2) := by
  have hr0 := lem722_r_pos hθ0 hθπ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  set Cl := lem722_C θ (lem722_B θ D) with hCl
  have hCl0 : 0 ≤ Cl := by
    rw [hCl]; unfold lem722_C lem722_B
    have hτ : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hpi := pi_pos
    have : 0 ≤ max D 0 / sin θ := div_nonneg (le_max_right _ _) hs.le
    positivity
  refine ⟨Cl + 1 / 2, min 1 (lem722_r θ), lt_min one_pos hr0, ?_⟩
  intro K X t δ m e hK hne hD hδ hδ0 harcβ harcα harcβ' harcα' hX hdisj hdisj' hmσ he hm
  have hδ1 : δ ≤ 1 := (hδ0.trans_le (min_le_left _ _)).le
  have hδr : δ ≤ lem722_r θ := (hδ0.trans_le (min_le_right _ _)).le
  have hδπ : δ < π - θ := by
    have := min_le_right (θ / 2) ((π - θ) / 2); rw [lem722_r] at hδr; linarith
  have hδθ : δ < θ := by
    have := min_le_left (θ / 2) ((π - θ) / 2); rw [lem722_r] at hδr; linarith
  have hT := lem722_tan_le hδ.le hδ1
  have hℓp := lem722_ellP_le hθ0 hθπ hK hne hD hδ.le hδ1 hδr (t := t)
  have hℓm := lem722_ellM_le hθ0 hθπ hK hne hD hδ.le hδ1 hδr (t := t)
  have hGlr : lem722_Gl θ K t ≤ lem722_Gr θ K t :=
    div_le_div_of_nonneg_right (by linarith [lem722_armGm_le hK hne θ t]) hs.le
  have hFm := lem722_armFm_eq θ K t
  -- the points that survive both neighboring wedges
  have hsurv : ∀ l ∈ {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X},
      0 ≤ l ∧ (l ≤ lem722_bstar θ K t δ ∨ l ≤ ellP θ K t δ) ∧
        (armFm θ K t - tan (θ / 2) - tan (δ / 2) ≤ l ∨ l ≤ ellM θ K t δ) := by
    rintro l ⟨hl, hlX⟩
    refine ⟨hl, ?_, ?_⟩
    · rcases lem722_mem_of_not_wedge (Set.disjoint_left.1 hdisj hlX) with h | h
      · exact Or.inl ((lem721_Hb_next hK hne hθ0 hθπ hδ hδθ harcα l).1 h)
      · exact Or.inr ((lem721_Hd_next hK hne hθ0 hθπ hδ hδπ harcβ l).1 h)
    · rcases lem722_mem_of_not_wedge (Set.disjoint_left.1 hdisj' hlX) with h | h
      · exact Or.inl ((lem721_Hb_prev hK hne hθ0 hθπ hδ hδθ harcα' l).1 h)
      · exact Or.inr ((lem721_Hd_prev hK hne hθ0 hθπ hδ hδθ harcβ' l).1 h)
  have hlen : lem722_bstar θ K t δ - (armFm θ K t - tan (θ / 2) - tan (δ / 2)) =
      2 * tan (δ / 2) - edgeLength K (al θ t) := by
    unfold lem722_bstar; rw [hFm]; ring
  constructor
  · set L := max 0 (max (ellM θ K t δ) (ellP θ K t δ)) with hL
    have hsub : {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} ⊆
        Icc 0 L ∪ Icc (armFm θ K t - tan (θ / 2) - tan (δ / 2)) (lem722_bstar θ K t δ) := by
      intro l hlX
      obtain ⟨hl, h1, h2⟩ := hsurv l hlX
      by_cases hc : l ≤ L
      · exact Or.inl ⟨hl, hc⟩
      · push Not at hc
        have hp : ellP θ K t δ < l :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hc
        have hm' : ellM θ K t δ < l :=
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hc
        exact Or.inr ⟨h2.resolve_right (not_le.2 hm'), h1.resolve_right (not_le.2 hp)⟩
    have h1 := lem722_measure hX hsub he hm
    rw [sub_zero, max_eq_left (le_max_left _ _), hlen] at h1
    have hLz : L ≤ δ * |lem722_Gr θ K t| + Cl * δ ^ 2 := by
      have ha : 0 ≤ δ * |lem722_Gr θ K t| := mul_nonneg hδ.le (abs_nonneg _)
      have hb : δ * lem722_Gl θ K t ≤ δ * |lem722_Gr θ K t| :=
        mul_le_mul_of_nonneg_left (hGlr.trans (le_abs_self _)) hδ.le
      have hc : -(δ * lem722_Gr θ K t) ≤ δ * |lem722_Gr θ K t| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hδ.le
      have hd : 0 ≤ Cl * δ ^ 2 := by positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    exact lem722_core hδ.le hmσ he hT hCl0 h1 hLz
  · intro hbP
    set L := max 0 (ellM θ K t δ) with hL
    have hsub : {l : ℝ | 0 ≤ l ∧ rayPt θ K t l ∈ X} ⊆
        Icc 0 L ∪ Icc (armFm θ K t - tan (θ / 2) - tan (δ / 2)) (lem722_bstar θ K t δ) := by
      intro l hlX
      obtain ⟨hl, h1, h2⟩ := hsurv l hlX
      have h1' : l ≤ lem722_bstar θ K t δ := h1.elim id fun h => h.trans hbP
      by_cases hc : l ≤ L
      · exact Or.inl ⟨hl, hc⟩
      · push Not at hc
        have hm' : ellM θ K t δ < l := lt_of_le_of_lt (le_max_right _ _) hc
        exact Or.inr ⟨h2.resolve_right (not_le.2 hm'), h1'⟩
    have h1 := lem722_measure hX hsub he hm
    rw [sub_zero, max_eq_left (le_max_left _ _), hlen] at h1
    have hLz : L ≤ δ * |max (lem722_Gl θ K t) 0| + Cl * δ ^ 2 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      have ha : 0 ≤ δ * max (lem722_Gl θ K t) 0 := mul_nonneg hδ.le (le_max_right _ _)
      have hb : δ * lem722_Gl θ K t ≤ δ * max (lem722_Gl θ K t) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
      have hd : 0 ≤ Cl * δ ^ 2 := by positivity
      exact max_le (by linarith) (by linarith)
    exact lem722_core hδ.le hmσ he hT hCl0 h1 hLz

end AngledSofa.Paper
