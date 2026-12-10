import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.Acute.CapNiche
import SofaProof.Acute.Defect

/-!
# Lemmas 7.2.1 and 7.2.2 for the obtuse problem: the neighboring walls on the inner rays

For a compact set `K` and a time `t`, put `q = q_K(t)`, `α = α(t)`, `β = β(t)`, and write the
arms through the face ends:

* `sF_r = q · v_α − e⁺_K(α)`, `sF_l = q · v_α − e⁻_K(α)`;
* `sG_r = e⁺_K(β) − q · v_β`, `sG_l = e⁻_K(β) − q · v_β`.

`armF θ K t = sF_l/s` and `armG θ K t = sG_r/s`. Let `T = (1 − cos δ)/sin δ = tan(δ/2)`.

**Lemma 7.2.1** ("These statements hold for polygons at every `0 < θ < π`"). Consider the point
`p(λ) = q − λ v_α` of the boundary ray of `W_K(t)` on the inner `α`-line. Avoiding the
neighboring wedge `W_K(t + δ)` forces `λ ≤ sF_r + T` or `λ sin(θ + δ) ≤ 1 − cos δ − sin δ · sG_r`,
and avoiding `W_K(t − δ)` forces `λ ≥ sF_l − T` or `λ sin(θ − δ) ≤ 1 − cos δ + sin δ · sG_l`.

The printed proof compares the inner lines through the face ends. For an upper bound on the
surviving part only the inequalities `h_K(α ± δ) ≥ c^±_α · u(α ± δ)` are needed, and these hold for
every compact `K`. So no polygon structure is used here. The mirror statements hold for the ray
`q + λ v_β`.

**Lemma 7.2.2** (the measure of the surviving part, `vol_U_*`, and the arithmetic `m_le_of`).
Since `sF_r − sF_l = −σ`, `σ = |e_K(α)|`, the interval between the two `α`-walls has length
`2T − σ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- `sF_r = q · v_α − e⁺_K(α)`. -/
def sFr (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪innerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t)

/-- `sF_l = q · v_α − e⁻_K(α)`. -/
def sFl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪innerC θ K t, v (al θ t)⟫ - edgeMin K (al θ t)

/-- `sG_r = e⁺_K(β) − q · v_β`. -/
def sGr (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := edgeMax K (be t) - ⟪innerC θ K t, v (be t)⟫

/-- `sG_l = e⁻_K(β) − q · v_β`. -/
def sGl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := edgeMin K (be t) - ⟪innerC θ K t, v (be t)⟫

/-- `T = (1 − cos δ)/sin δ = tan(δ/2)`. -/
def tanH (δ : ℝ) : ℝ := (1 - cos δ) / sin δ

theorem armF_eq_sFl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : armF θ K t = sFl θ K t / sin θ := rfl

theorem armG_eq_sGr (θ : ℝ) (K : Set ℝ²) (t : ℝ) : armG θ K t = sGr θ K t / sin θ := rfl

theorem sFr_sub_sFl (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    sFr θ K t - sFl θ K t = -edgeLength K (al θ t) := by
  simp only [sFr, sFl, edgeLength]; ring

theorem sGr_sub_sGl (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    sGr θ K t - sGl θ K t = edgeLength K (be t) := by
  simp only [sGr, sGl, edgeLength]; ring

theorem al_add (θ t δ : ℝ) : al θ (t + δ) = al θ t + δ := by simp only [al]; ring

theorem be_add (t δ : ℝ) : be (t + δ) = be t + δ := by simp only [be]; ring

theorem al_sub (θ t δ : ℝ) : al θ (t - δ) = al θ t + -δ := by simp only [al]; ring

theorem be_sub (t δ : ℝ) : be (t - δ) = be t + -δ := by simp only [be]; ring

/-- The support at a rotated normal is at least that of the face end. -/
theorem supp_ge_vtxP (hK : IsCompact K) (hne : K.Nonempty) (ψ δ : ℝ) :
    supportFn K ψ * cos δ + edgeMax K ψ * sin δ ≤ supportFn K (ψ + δ) := by
  have h := le_supportFn hK (vtxP_mem hK hne ψ) (ψ + δ)
  rw [inner_u_decomp_at _ (ψ + δ) ψ, inner_vtxP_u, inner_vtxP_v,
    show ψ + δ - ψ = δ by ring] at h
  exact h

theorem supp_ge_vtxM (hK : IsCompact K) (hne : K.Nonempty) (ψ δ : ℝ) :
    supportFn K ψ * cos δ - edgeMin K ψ * sin δ ≤ supportFn K (ψ + -δ) := by
  have h := le_supportFn hK (vtxM_mem hK hne ψ) (ψ + -δ)
  rw [inner_u_decomp_at _ (ψ + -δ) ψ, inner_vtxM_u, inner_vtxM_v,
    show ψ + -δ - ψ = -δ by ring, cos_neg, sin_neg] at h
  linarith

section Ray

variable (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hK : IsCompact K) (hne : K.Nonempty)
include hθ hc hK hne

/-! ## The `α`-ray `q − λ v_α` -/

theorem ray_al_next {t δ l : ℝ} (hδ : 0 < sin δ)
    (h : innerC θ K t - l • v (al θ t) ∉ wedgeS θ K (t + δ)) :
    l ≤ sFr θ K t + tanH δ ∨ l * sin (θ + δ) ≤ 1 - cos δ - sin δ * sGr θ K t := by
  set q := innerC θ K t
  set p := q - l • v (al θ t)
  have hpa : ⟪p, u (al θ t)⟫ = supportFn K (al θ t) - 1 := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_u, mul_zero, sub_zero]
    exact inner_innerC_u_al hθ hc K t
  have hpav : ⟪p, v (al θ t)⟫ = ⟪q, v (al θ t)⟫ - l := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_v, mul_one]
  have hpb : ⟪p, u (be t)⟫ = supportFn K (be t) - 1 - l * sin θ := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_al_u_be]
    rw [inner_innerC_u_be hθ hc K t]
  have hpbv : ⟪p, v (be t)⟫ = ⟪q, v (be t)⟫ - l * cos θ := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_al_v_be]
  have hW : ¬ (⟪p, u (al θ (t + δ))⟫ < supportFn K (al θ (t + δ)) - 1 ∧
      ⟪p, u (be (t + δ))⟫ < supportFn K (be (t + δ)) - 1) := h
  rw [not_and_or, not_lt, not_lt] at hW
  rcases hW with hW | hW
  · left
    rw [al_add, inner_u_decomp_at p _ (al θ t), show al θ t + δ - al θ t = δ by ring, hpa,
      hpav] at hW
    have h2 := supp_ge_vtxP hK hne (al θ t) δ
    have key : (1 - cos δ) ≥ sin δ * (l - sFr θ K t) := by
      simp only [sFr]; nlinarith
    rw [tanH, ← sub_le_iff_le_add', le_div_iff₀ hδ]
    linarith
  · right
    rw [be_add, inner_u_decomp_at p _ (be t), show be t + δ - be t = δ by ring, hpb,
      hpbv] at hW
    have h2 := supp_ge_vtxP hK hne (be t) δ
    rw [sin_add]
    simp only [sGr]
    nlinarith

theorem ray_al_prev {t δ l : ℝ} (hδ : 0 < sin δ)
    (h : innerC θ K t - l • v (al θ t) ∉ wedgeS θ K (t - δ)) :
    sFl θ K t - tanH δ ≤ l ∨ l * sin (θ - δ) ≤ 1 - cos δ + sin δ * sGl θ K t := by
  set q := innerC θ K t
  set p := q - l • v (al θ t)
  have hpa : ⟪p, u (al θ t)⟫ = supportFn K (al θ t) - 1 := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_u, mul_zero, sub_zero]
    exact inner_innerC_u_al hθ hc K t
  have hpav : ⟪p, v (al θ t)⟫ = ⟪q, v (al θ t)⟫ - l := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_v, mul_one]
  have hpb : ⟪p, u (be t)⟫ = supportFn K (be t) - 1 - l * sin θ := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_al_u_be]
    rw [inner_innerC_u_be hθ hc K t]
  have hpbv : ⟪p, v (be t)⟫ = ⟪q, v (be t)⟫ - l * cos θ := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_v_al_v_be]
  have hW : ¬ (⟪p, u (al θ (t - δ))⟫ < supportFn K (al θ (t - δ)) - 1 ∧
      ⟪p, u (be (t - δ))⟫ < supportFn K (be (t - δ)) - 1) := h
  rw [not_and_or, not_lt, not_lt] at hW
  rcases hW with hW | hW
  · left
    rw [al_sub, inner_u_decomp_at p _ (al θ t), show al θ t + -δ - al θ t = -δ by ring,
      cos_neg, sin_neg, hpa, hpav] at hW
    have h2 := supp_ge_vtxM hK hne (al θ t) δ
    have key : (1 - cos δ) ≥ sin δ * (sFl θ K t - l) := by
      simp only [sFl]; nlinarith
    rw [tanH, sub_le_comm, le_div_iff₀ hδ]
    linarith
  · right
    rw [be_sub, inner_u_decomp_at p _ (be t), show be t + -δ - be t = -δ by ring,
      cos_neg, sin_neg, hpb, hpbv] at hW
    have h2 := supp_ge_vtxM hK hne (be t) δ
    rw [sin_sub]
    simp only [sGl]
    nlinarith

/-! ## The `β`-ray `q + λ v_β` -/

theorem ray_be_prev {t δ l : ℝ} (hδ : 0 < sin δ)
    (h : innerC θ K t + l • v (be t) ∉ wedgeS θ K (t - δ)) :
    l ≤ sGl θ K t + tanH δ ∨ l * sin (θ + δ) ≤ 1 - cos δ - sin δ * sFl θ K t := by
  set q := innerC θ K t
  set p := q + l • v (be t)
  have hpb : ⟪p, u (be t)⟫ = supportFn K (be t) - 1 := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_u, mul_zero, add_zero]
    exact inner_innerC_u_be hθ hc K t
  have hpbv : ⟪p, v (be t)⟫ = ⟪q, v (be t)⟫ + l := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_v, mul_one]
  have hpa : ⟪p, u (al θ t)⟫ = supportFn K (al θ t) - 1 - l * sin θ := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_be_u_al]
    rw [inner_innerC_u_al hθ hc K t]; ring
  have hpav : ⟪p, v (al θ t)⟫ = ⟪q, v (al θ t)⟫ + l * cos θ := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_be_v_al]
  have hW : ¬ (⟪p, u (al θ (t - δ))⟫ < supportFn K (al θ (t - δ)) - 1 ∧
      ⟪p, u (be (t - δ))⟫ < supportFn K (be (t - δ)) - 1) := h
  rw [not_and_or, not_lt, not_lt] at hW
  rcases hW with hW | hW
  · right
    rw [al_sub, inner_u_decomp_at p _ (al θ t), show al θ t + -δ - al θ t = -δ by ring,
      cos_neg, sin_neg, hpa, hpav] at hW
    have h2 := supp_ge_vtxM hK hne (al θ t) δ
    rw [sin_add]
    simp only [sFl]
    nlinarith
  · left
    rw [be_sub, inner_u_decomp_at p _ (be t), show be t + -δ - be t = -δ by ring,
      cos_neg, sin_neg, hpb, hpbv] at hW
    have h2 := supp_ge_vtxM hK hne (be t) δ
    have key : (1 - cos δ) ≥ sin δ * (l - sGl θ K t) := by
      simp only [sGl]; nlinarith
    rw [tanH, ← sub_le_iff_le_add', le_div_iff₀ hδ]
    linarith

theorem ray_be_next {t δ l : ℝ} (hδ : 0 < sin δ)
    (h : innerC θ K t + l • v (be t) ∉ wedgeS θ K (t + δ)) :
    sGr θ K t - tanH δ ≤ l ∨ l * sin (θ - δ) ≤ 1 - cos δ + sin δ * sFr θ K t := by
  set q := innerC θ K t
  set p := q + l • v (be t)
  have hpb : ⟪p, u (be t)⟫ = supportFn K (be t) - 1 := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_u, mul_zero, add_zero]
    exact inner_innerC_u_be hθ hc K t
  have hpbv : ⟪p, v (be t)⟫ = ⟪q, v (be t)⟫ + l := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_v, mul_one]
  have hpa : ⟪p, u (al θ t)⟫ = supportFn K (al θ t) - 1 - l * sin θ := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_be_u_al]
    rw [inner_innerC_u_al hθ hc K t]; ring
  have hpav : ⟪p, v (al θ t)⟫ = ⟪q, v (al θ t)⟫ + l * cos θ := by
    simp only [p, inner_add_left, real_inner_smul_left, inner_v_be_v_al]
  have hW : ¬ (⟪p, u (al θ (t + δ))⟫ < supportFn K (al θ (t + δ)) - 1 ∧
      ⟪p, u (be (t + δ))⟫ < supportFn K (be (t + δ)) - 1) := h
  rw [not_and_or, not_lt, not_lt] at hW
  rcases hW with hW | hW
  · right
    rw [al_add, inner_u_decomp_at p _ (al θ t), show al θ t + δ - al θ t = δ by ring, hpa,
      hpav] at hW
    have h2 := supp_ge_vtxP hK hne (al θ t) δ
    rw [sin_sub]
    simp only [sFr]
    nlinarith
  · left
    rw [be_add, inner_u_decomp_at p _ (be t), show be t + δ - be t = δ by ring, hpb,
      hpbv] at hW
    have h2 := supp_ge_vtxP hK hne (be t) δ
    have key : (1 - cos δ) ≥ sin δ * (sGr θ K t - l) := by
      simp only [sGr]; nlinarith
    rw [tanH, sub_le_comm, le_div_iff₀ hδ]
    linarith

end Ray

/-! ## Lemma 7.2.2: the measure of the surviving part -/

theorem vol_both {S : Set ℝ} {lp lm A B : ℝ}
    (hS : ∀ l ∈ S, 0 ≤ l ∧ (l ≤ B ∨ l ≤ lp) ∧ (A ≤ l ∨ l ≤ lm)) :
    volume S ≤ ENNReal.ofReal (max 0 (max lp lm)) + ENNReal.ofReal (B - A) := by
  have hsub : S ⊆ Icc 0 (max 0 (max lp lm)) ∪ Icc A B := by
    intro l hl
    obtain ⟨h0, h1, h2⟩ := hS l hl
    by_cases hp : l ≤ lp
    · exact Or.inl ⟨h0, le_trans hp (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    by_cases hm : l ≤ lm
    · exact Or.inl ⟨h0, le_trans hm (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    exact Or.inr ⟨h2.resolve_right hm, h1.resolve_right hp⟩
  calc volume S ≤ volume (Icc 0 (max 0 (max lp lm)) ∪ Icc A B) := measure_mono hsub
    _ ≤ volume (Icc 0 (max 0 (max lp lm))) + volume (Icc A B) := measure_union_le _ _
    _ = _ := by rw [Real.volume_Icc, Real.volume_Icc, sub_zero]

theorem vol_both' {S : Set ℝ} {lp lm A B : ℝ} (hB : lp ≤ B)
    (hS : ∀ l ∈ S, 0 ≤ l ∧ (l ≤ B ∨ l ≤ lp) ∧ (A ≤ l ∨ l ≤ lm)) :
    volume S ≤ ENNReal.ofReal (max 0 lm) + ENNReal.ofReal (B - A) := by
  have hsub : S ⊆ Icc 0 (max 0 lm) ∪ Icc A B := by
    intro l hl
    obtain ⟨h0, h1, h2⟩ := hS l hl
    have h1' : l ≤ B := h1.elim id fun h => h.trans hB
    by_cases hm : l ≤ lm
    · exact Or.inl ⟨h0, le_trans hm (le_max_right _ _)⟩
    exact Or.inr ⟨h2.resolve_right hm, h1'⟩
  calc volume S ≤ volume (Icc 0 (max 0 lm) ∪ Icc A B) := measure_mono hsub
    _ ≤ volume (Icc 0 (max 0 lm)) + volume (Icc A B) := measure_union_le _ _
    _ = _ := by rw [Real.volume_Icc, Real.volume_Icc, sub_zero]

theorem vol_one {S : Set ℝ} {lp B : ℝ} (hB : B ≤ 0) (hS : ∀ l ∈ S, 0 ≤ l ∧ (l ≤ B ∨ l ≤ lp)) :
    volume S ≤ ENNReal.ofReal (max 0 lp) := by
  have hsub : S ⊆ Icc 0 (max 0 lp) := by
    intro l hl
    obtain ⟨h0, h1⟩ := hS l hl
    refine ⟨h0, ?_⟩
    rcases h1 with h | h
    · exact le_trans (h.trans hB) (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  calc volume S ≤ volume (Icc 0 (max 0 lp)) := measure_mono hsub
    _ = _ := by rw [Real.volume_Icc, sub_zero]

/-- **The arithmetic of Lemma 7.2.2**: from `m ≤ σ` and `m ≤ L + (2T − σ)⁺ + e`,
`m ≤ max(L + e, (L + e + 2T)/2)`. ("The inverse of `x ↦ x − (δ − x)⁺` is
`y ↦ max(y, (y + δ)/2)`.") -/
theorem m_le_of {m : ℝ≥0∞} {σ L T2 e : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) (he : 0 ≤ e)
    (h1 : m ≤ ENNReal.ofReal σ)
    (h2 : m ≤ ENNReal.ofReal L + ENNReal.ofReal (T2 - σ) + ENNReal.ofReal e) :
    m ≤ ENNReal.ofReal (max (L + e) ((L + e + T2) / 2)) := by
  have hm : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  rw [← ENNReal.ofReal_toReal hm] at h1 h2 ⊢
  set x := m.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  refine ENNReal.ofReal_le_ofReal ?_
  have hx1 : x ≤ σ := (ENNReal.ofReal_le_ofReal_iff hσ).1 h1
  by_cases hT : T2 ≤ σ
  · rw [ENNReal.ofReal_of_nonpos (by linarith : T2 - σ ≤ 0), add_zero,
      ← ENNReal.ofReal_add hL he, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    exact h2.trans (le_max_left _ _)
  · push Not at hT
    rw [← ENNReal.ofReal_add hL (by linarith), ← ENNReal.ofReal_add (by linarith) he,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    refine le_trans ?_ (le_max_right _ _)
    linarith

end AngledSofa.Obtuse.PatternI.C2076.E2023
