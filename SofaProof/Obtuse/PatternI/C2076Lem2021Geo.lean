import SofaProof.Obtuse.PatternI.C2076Prop2031
import SofaProof.Acute.RotationBounds
import Sofa.Thm152

/-!
# Lemma 20.2.1: frames, rectangles and slack

Tools for the proof of Lemma 20.2.1 (`C2076Lem2021Al.lean`).

* The frame at the normal `φ`: `rot φ !₂[x, y] = x u_φ + y v_φ`. Its rectangles
  `rot φ '' rect B A = {x u_φ + y v_φ : x ∈ B, y ∈ A}` have area `|B| · |A|` (`volume_rot_rect`).
  The line `σ ↦ a u_φ + σ v_φ` is an isometry, so `H¹` of its image is the length of the parameter
  set (`hausdorffMeasure_line_image`).
* `slack`: if a linear constraint holds at the two ends of a segment on the line `z · u_φ = a`,
  and either the constraint is not parallel to the line or moving along `u_φ` does not increase
  it, then it holds with a uniform margin after a small displacement along `u_φ` over every
  compact part of the open segment.
* `finish`: the limit argument that turns the gain, loss and first-variation estimates into the
  inequality of Lemma 20.2.1.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.L2021

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Frames and rectangles -/

/-- The rectangle `{z : z₀ ∈ B, z₁ ∈ A}`. -/
def rect (B A : Set ℝ) : Set ℝ² := {z | z 0 ∈ B ∧ z 1 ∈ A}

theorem volume_rect (B A : Set ℝ) : volume (rect B A) = volume B * volume A := by
  have : rect B A = toProdR ⁻¹' (B ×ˢ A) := by ext z; rfl
  rw [this, toProdR_measurePreserving.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

theorem volume_rot_rect (φ : ℝ) (B A : Set ℝ) :
    volume (rot φ '' rect B A) = volume B * volume A := by
  rw [volume_rot_image, volume_rect]

theorem rot_mk (φ x y : ℝ) : rot φ !₂[x, y] = x • u φ + y • v φ := by
  rw [rot_eq_smul]; simp

theorem inner_rot_mk_u (φ x y : ℝ) : ⟪rot φ !₂[x, y], u φ⟫ = x := by
  rw [rot_mk, inner_add_smul_u_v]

theorem inner_rot_mk_v (φ x y : ℝ) : ⟪rot φ !₂[x, y], v φ⟫ = y := by
  rw [rot_mk, inner_add_smul_v_v]

theorem inner_rot_mk (φ x y : ℝ) (w : ℝ²) :
    ⟪rot φ !₂[x, y], w⟫ = x * ⟪u φ, w⟫ + y * ⟪v φ, w⟫ := by
  rw [rot_mk, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem eq_rot_mk (φ : ℝ) (z : ℝ²) : z = rot φ !₂[⟪z, u φ⟫, ⟪z, v φ⟫] := by
  rw [rot_mk]; exact decomp_u_v φ z

theorem mem_rot_rect {φ : ℝ} {B A : Set ℝ} {z : ℝ²} :
    z ∈ rot φ '' rect B A ↔ ⟪z, u φ⟫ ∈ B ∧ ⟪z, v φ⟫ ∈ A := by
  constructor
  · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
    have e : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [e, inner_rot_mk_u, inner_rot_mk_v]
    exact ⟨hp0, hp1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨!₂[⟪z, u φ⟫, ⟪z, v φ⟫], ⟨by simpa using h0, by simpa using h1⟩, (eq_rot_mk φ z).symm⟩

theorem rot_mk_sub (φ x x' y y' : ℝ) :
    rot φ !₂[x, y] - rot φ !₂[x', y'] = (x - x') • u φ + (y - y') • v φ := by
  rw [rot_mk, rot_mk, sub_smul, sub_smul]; abel

theorem dist_rot_mk_left (φ x x' y : ℝ) :
    dist (rot φ !₂[x, y]) (rot φ !₂[x', y]) = |x - x'| := by
  rw [dist_eq_norm, rot_mk_sub, sub_self, zero_smul, add_zero, norm_smul, norm_u,
    Real.norm_eq_abs, mul_one]

theorem dist_rot_mk_right (φ x y y' : ℝ) :
    dist (rot φ !₂[x, y]) (rot φ !₂[x, y']) = |y - y'| := by
  rw [dist_eq_norm, rot_mk_sub, sub_self, zero_smul, zero_add, norm_smul, norm_v,
    Real.norm_eq_abs, mul_one]

theorem continuous_rot_mk_right (φ x : ℝ) : Continuous fun y : ℝ => rot φ !₂[x, y] := by
  have : (fun y : ℝ => rot φ !₂[x, y]) = fun y => x • u φ + y • v φ := funext (rot_mk φ x)
  rw [this]; fun_prop

theorem isometry_rot_mk_right (φ x : ℝ) : Isometry fun y : ℝ => rot φ !₂[x, y] :=
  Isometry.of_dist_eq fun y y' => by rw [dist_rot_mk_right, Real.dist_eq]

theorem hausdorffMeasure_line_image (φ x : ℝ) (X : Set ℝ) :
    μH[1] ((fun y : ℝ => rot φ !₂[x, y]) '' X) = volume X := by
  rw [(isometry_rot_mk_right φ x).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

/-! ## Slack -/

/-- **Slack along a side.** Let `f(σ) = ⟪a u_φ + σ v_φ, w⟫ ≤ h` at `σ = e₀` and `σ = e₁`, and let
`e₀ < s₀`, `s₁ < e₁`. If `⟪v_φ, w⟫ ≠ 0` or `⟪u_φ, w⟫ ≤ 0`, then for all small `κ > 0`,
`⟪(a + ζ) u_φ + σ v_φ, w⟫ ≤ h` for `σ ∈ [s₀, s₁]` and `0 ≤ ζ ≤ κ`. -/
theorem slack {φ a e₀ e₁ s₀ s₁ h : ℝ} {w : ℝ²} (h0 : ⟪rot φ !₂[a, e₀], w⟫ ≤ h)
    (h1 : ⟪rot φ !₂[a, e₁], w⟫ ≤ h) (hs0 : e₀ < s₀) (hs1 : s₁ < e₁)
    (hw : ⟪v φ, w⟫ ≠ 0 ∨ ⟪u φ, w⟫ ≤ 0) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ σ ∈ Icc s₀ s₁, ∀ ζ ∈ Icc 0 κ, ⟪rot φ !₂[a + ζ, σ], w⟫ ≤ h := by
  rw [inner_rot_mk] at h0 h1
  set A := ⟪u φ, w⟫
  set B := ⟪v φ, w⟫
  simp only [inner_rot_mk]
  -- the affine bound on `[e₀, e₁]`
  have hlin : ∀ σ, e₀ ≤ σ → σ ≤ e₁ → σ * B ≤ max (e₀ * B) (e₁ * B) := by
    intro σ hσ0 hσ1
    rcases le_total 0 B with hB | hB
    · exact (mul_le_mul_of_nonneg_right hσ1 hB).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hσ0 hB).trans (le_max_left _ _)
  rcases hw with hB | hA
  · by_cases hss : s₀ ≤ s₁
    · set g := h - (a * A + max (s₀ * B) (s₁ * B)) with hg
      have hlt : ∀ σ, e₀ < σ → σ < e₁ → a * A + σ * B < h := by
        intro σ hσ0 hσ1
        rcases lt_or_gt_of_ne hB with hB' | hB'
        · have := mul_lt_mul_of_neg_right hσ0 hB'
          linarith
        · have := mul_lt_mul_of_pos_right hσ1 hB'
          linarith
      have hg0 : 0 < g := by
        have := hlt s₀ hs0 (by linarith)
        have := hlt s₁ (by linarith) hs1
        rcases le_total (s₀ * B) (s₁ * B) with hm | hm
        · rw [hg, max_eq_right hm]; linarith
        · rw [hg, max_eq_left hm]; linarith
      have hκ : 0 < g / (|A| + 1) := div_pos hg0 (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hκ] with κ hκ' σ hσ ζ hζ
      have h1' : σ * B ≤ max (s₀ * B) (s₁ * B) := by
        rcases le_total 0 B with hB0 | hB0
        · exact (mul_le_mul_of_nonneg_right hσ.2 hB0).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right hσ.1 hB0).trans (le_max_left _ _)
      have h2 : ζ * A ≤ ζ * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hζ.1
      have h3 : ζ * |A| ≤ κ * |A| := mul_le_mul_of_nonneg_right hζ.2 (abs_nonneg A)
      have h4 : κ * (|A| + 1) < g := (lt_div_iff₀ (by positivity)).1 hκ'.2
      have h5 : κ * |A| ≤ κ * (|A| + 1) := by nlinarith [hκ'.1]
      nlinarith
    · filter_upwards with κ σ hσ
      exact absurd (hσ.1.trans hσ.2) hss
  · filter_upwards with κ σ hσ ζ hζ
    have := hlin σ (by linarith [hσ.1]) (by linarith [hσ.2])
    have hζA : ζ * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ.1 hA
    have hmax : max (e₀ * B) (e₁ * B) ≤ h - a * A := by
      rw [max_le_iff]; constructor <;> linarith
    nlinarith

/-! ## The limit argument -/

/-- **The limit argument** of Lemma 20.2.1. Let `G(η)` and `L(η)` be the gain and the loss of
the first variation. Suppose that
* for every `γ > 0` there is `d` with `m ≤ d + γ` and `G(η) ≥ η d` for small `η > 0`;
* for every `γ > 0`, `L(η) ≤ η (U + γ)` for small `η > 0`;
* for every `ε' > e`, `G(η) − L(η) ≤ ε' η` for small `η > 0`.
Then `m ≤ U + e`. -/
theorem finish {m Ub : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) {G L : ℝ → ℝ≥0∞}
    (hgain : ∀ γ > (0 : ℝ), ∃ d : ℝ≥0∞, d ≠ ∞ ∧ m ≤ d + ENNReal.ofReal γ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ENNReal.ofReal η * d ≤ G η)
    (hloss : ∀ γ > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), L η ≤ ENNReal.ofReal η * (Ub + ENNReal.ofReal γ))
    (hvar : ∀ ε' > e, ∀ᶠ η in 𝓝[>] (0 : ℝ), (G η).toReal - (L η).toReal ≤ ε' * η)
    (hGfin : ∀ᶠ η in 𝓝[>] (0 : ℝ), G η ≠ ∞) : m ≤ Ub + ENNReal.ofReal e := by
  by_cases hU : Ub = ∞
  · rw [hU, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set γ : ℝ := (ε : ℝ) / 3 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; exact div_pos (by exact_mod_cast hε) (by norm_num)
  obtain ⟨d, hd, hmd, hG⟩ := hgain γ hγ0
  have hev := (hG.and ((hloss γ hγ0).and ((hvar (e + γ) (by linarith)).and
    (hGfin.and self_mem_nhdsWithin))))
  obtain ⟨η, hGη, hLη, hvη, hGf, hη0⟩ := hev.exists
  have hη0' : (0 : ℝ) < η := hη0
  have hUγ : Ub + ENNReal.ofReal γ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hU, ENNReal.ofReal_ne_top⟩
  have hGr : η * d.toReal ≤ (G η).toReal := by
    have := ENNReal.toReal_mono hGf hGη
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0'.le] at this
  have hLr : (L η).toReal ≤ η * (Ub.toReal + γ) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUγ) hLη
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0'.le, ENNReal.toReal_add hU
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hγ0.le] at this
  have hdr : d.toReal ≤ e + Ub.toReal + 2 * γ := by
    have h1 : η * d.toReal ≤ η * (e + Ub.toReal + 2 * γ) := by nlinarith
    exact le_of_mul_le_mul_left h1 hη0'
  have hmfin : m ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hd, ENNReal.ofReal_ne_top⟩) hmd
  have hmr : m.toReal ≤ d.toReal + γ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hd, ENNReal.ofReal_ne_top⟩) hmd
    rwa [ENNReal.toReal_add hd ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hγ0.le] at this
  calc m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal hmfin).symm
    _ ≤ ENNReal.ofReal (Ub.toReal + e + (ε : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal; rw [hγ] at hdr hmr; linarith
    _ = Ub + ENNReal.ofReal e + ε := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_toReal hU, ENNReal.ofReal_coe_nnreal]

end AngledSofa.Obtuse.PatternI.C2076.L2021
