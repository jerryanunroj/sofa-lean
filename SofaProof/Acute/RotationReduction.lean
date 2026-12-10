import SofaProof.Acute.RotationMotion
import SofaProof.Acute.MaxCap
import SofaProof.Obtuse.Interfaces

/-!
# Reduction to monotone rotation (Lemma 11.1.1, Theorem 11.3.1)

For `0 < θ ≤ π/2` and a balanced maximum θ-cap `K*`, every moving sofa has area at most
`A(K*)`, and `µ(θ) = A(K*)`.

The proof follows Section 11.3. A moving sofa of area at most `H(θ)` is handled by the
Hammersley cap (Lemma 5.6.1) and Theorem 6.6.3(c). A larger sofa has net rotation `ω > 0`
(Lemma 11.1.1, from Lemma 3.2.1, Lemma 3.3.3 and Proposition 3.3.4(b)), and a translate of it
rotates by `min(ω, θ)` in standard position. If `ω ≥ θ`, Theorem 5.5.5(b) and Theorem 6.6.3(c)
bound it by `A(K*)`. If `0 < ω < θ`, they bound it by `A_ω(B)` for a balanced maximum ω-cap `B`,
and the corner lemma (Theorems 11.2.2 and 11.2.3) turns `B ∖ N(B)` into a full-turn sofa in
standard position.

## Named inputs

* `Obtuse.Lem321` (Lemma 3.2.1, shared with Part III, track U1).
* `Lem333` (Lemma 3.3.3 in the form used by Lemma 11.1.1).
* `Prop334b` (Proposition 3.3.4(b), the exit bound).
* `Lemma561Cap` (Lemma 5.6.1 at the level of caps, `Interfaces.lean`).
* `CornerStep` (Theorems 11.2.2 and 11.2.3 with `m = H(θ)`).

## Main statements

* `hammersleyH_bounds`: `1/sin θ ≤ H(θ)` and `sec(θ/2) ≤ H(θ)`.
* `exists_translate_isStdSofa`: the normalization step of Lemma 11.1.1.
* `volume_le_areaθ_of_isMovingSofa`, `sofaConstantLeArea_of`: Theorem 11.3.1, upper half.
* `ofReal_areaθ_le_sofaConstant`: Theorem 11.3.1, lower half (unconditional).
* `thm1131_of`: **Theorem 11.3.1**.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal unitInterval

/-! ## Named inputs -/

/-- **Lemma 3.3.3**, in the form used by Lemma 11.1.1: at time `(θ − π)/2` the two outer normals
are `u(∓θ/2)`, symmetric about the horizontal, so every horizontal line meets the hallway in a
segment of length `sec(θ/2)`. Hence a compact set in the strip `P` that fits this hallway has
area at most `sec(θ/2)`. -/
def Lem333 : Prop :=
  ∀ θ, 0 < θ → θ < π → ∀ (S : Set ℝ²) (y : ℝ²), IsCompact S → S ⊆ Hstrip →
    S ⊆ hallAt θ ((θ - π) / 2) y → volume S ≤ ENNReal.ofReal (1 / cos (θ / 2))

/-- **Proposition 3.3.4(b)** (exit bound): a set of `S_ω` lies in the parallelogram cut from
the strip `P` by the exit strip with normal `u_α(ω)`, of area `1/sin(θ − ω)`. -/
def Prop334b : Prop :=
  ∀ θ ω, 0 < θ → θ < π → θ - π < ω → ω < θ → ∀ S ∈ Obtuse.classOmega θ ω,
    volume S ≤ ENNReal.ofReal (1 / sin (θ - ω))

/-- **Theorems 11.2.2 and 11.2.3** (side-length bounds and the corner lemma, with
`m = H(θ)`), in the form used by Theorem 11.3.1: if `0 < ω < θ ≤ π/2` and the balanced maximum
ω-cap `B` has `A_ω(B) ≥ H(θ)`, then a rotated and translated copy of `B ∖ N_ω(B)` (of area
`A_ω(B)` by Theorem 5.5.5(a)) is a sofa rotating by `θ` in standard position. -/
def CornerStep : Prop :=
  ∀ θ ω (B : Set ℝ²), 0 < ω → ω < θ → θ ≤ π / 2 → IsBalancedMaxCapθ θ ω B →
    hammersleyH θ ≤ areaθ θ ω B →
    ∃ S, IsStdSofa θ θ S ∧ areaθ θ ω B ≤ (volume S).toReal

/-! ## Bounds on the Hammersley area -/

theorem sin_mul_cos_lt {θ : ℝ} (hθ0 : 0 < θ) : sin θ * cos θ < θ := by
  have h := sin_lt (by linarith : 0 < 2 * θ)
  rw [sin_two_mul] at h
  linarith

/-- `1/sin θ ≤ H(θ)` and `sec(θ/2) ≤ H(θ)` for `0 < θ ≤ π/2` (used in Lemma 11.1.1). -/
theorem hammersleyH_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    1 / sin θ ≤ hammersleyH θ ∧ 1 / cos (θ / 2) ≤ hammersleyH θ := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hz0 : 0 < θ - sin θ * cos θ := sub_pos.2 (sin_mul_cos_lt hθ0)
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hz1 : θ - sin θ * cos θ ≤ 8 / 5 := by nlinarith [mul_nonneg hs0.le hc0]
  -- `θ sin θ + cos θ ≥ 1` (Jordan's inequality and `cos θ ≥ 1 − θ²/2`)
  have hJ : 2 / π * θ ≤ sin θ := mul_le_sin hθ0.le hθ1
  have hcb : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have h2pi : 1 / 2 < 2 / π := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hkey : 1 ≤ θ * sin θ + cos θ := by nlinarith [mul_le_mul_of_nonneg_left hJ hθ0.le]
  have hA : 1 / sin θ ≤ θ + cos θ / sin θ := by
    have e : θ + cos θ / sin θ = (θ * sin θ + cos θ) / sin θ := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right hkey hs0.le
  have hB : 0 < sin θ ^ 2 / (θ - sin θ * cos θ) := by positivity
  have hH : hammersleyH θ = θ + cos θ / sin θ + sin θ ^ 2 / (θ - sin θ * cos θ) := rfl
  refine ⟨by rw [hH]; linarith, ?_⟩
  -- `sec(θ/2) ≤ 3/2 ≤ 1/sin θ + 5 sin² θ / 8 ≤ H(θ)`
  have hc2 : 2 / 3 ≤ cos (θ / 2) := by
    have h1 : cos (π / 4) ≤ cos (θ / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_pi_div_four] at h1
    have h2 : (4 / 3 : ℝ) ≤ √2 := by
      rw [show (4 / 3 : ℝ) = √((4 / 3) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    linarith
  have hsec : 1 / cos (θ / 2) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hC : 5 * sin θ ^ 2 / 8 ≤ sin θ ^ 2 / (θ - sin θ * cos θ) := by
    rw [div_le_div_iff₀ (by norm_num) hz0]
    nlinarith [sq_nonneg (sin θ)]
  have hD : 3 / 2 ≤ 1 / sin θ + 5 * sin θ ^ 2 / 8 := by
    have hcube : 0 ≤ (sin θ - 9 / 10) ^ 2 * (sin θ + 9 / 5) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    rw [div_add' _ _ _ hs0.ne', le_div_iff₀ hs0]
    nlinarith
  rw [hH]; linarith

/-! ## Lemma 11.1.1: normalization -/

variable {θ ω : ℝ}

/-- The normalization step of Lemma 11.1.1: a compact connected set in `P` that fits the
hallways for `t ∈ [0, ω]` and has width at most one along `u_α(ω)` has a translate in standard
position. -/
theorem exists_translate_isStdSofa (hs : Setup θ ω) {s : Set ℝ²} (hc : IsCompact s)
    (hconn : IsConnected s) (hP : s ⊆ Hstrip) (hfit : ∀ t ∈ Icc 0 ω, ∃ y, s ⊆ hallAt θ t y)
    (hw : ∀ p ∈ s, supportFn s (al θ ω) - 1 ≤ ⟪p, u (al θ ω)⟫) :
    ∃ q : ℝ², IsStdSofa θ ω ((· + q) '' s) := by
  have hne := hconn.nonempty
  set δ := 1 - supportFn s (π / 2) with hδ
  have htop : supportFn s (π / 2) ≤ 1 :=
    (supportFn_le_iff hc hne _ _).2 fun p hp => by rw [inner_u_pi_div_two]; exact (hP hp).2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, supportFn s (al θ ω) + ⟪(!₂[a, δ] : ℝ²), u (al θ ω)⟫ = 1 := by
    rcases eq_or_lt_of_le hs.ω_le with heq | hlt
    · refine ⟨0, ?_⟩
      rw [heq, al_self, inner_u_pi_div_two]
      simp [hδ]
    · have hsε : 0 < sin (θ - ω) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le, hs.ω_pos, pi_pos])
      refine ⟨(1 - supportFn s (al θ ω) - δ * cos (θ - ω)) / sin (θ - ω), ?_⟩
      rw [inner_u_al]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
  set q : ℝ² := !₂[a, δ] with hq
  have hsupp := supportFn_translate hc hne q
  refine ⟨q, ⟨hc.image (continuous_add_const q),
    hconn.image _ (continuous_add_const q).continuousOn, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := (hP hp)
    have h2 := le_supportFn hc hp (π / 2)
    have h3 := le_supportFn hc hp (al θ ω)
    have h4 := hw p hp
    rw [inner_u_pi_div_two] at h2
    have e1 : (p + q) 1 = p 1 + δ := by simp [hq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e1]; linarith [h1.1]
    · rw [e1]; linarith
    · rw [inner_add_left]; linarith
    · rw [inner_add_left]; linarith
  · rw [hsupp, inner_u_pi_div_two]
    simp [hq, hδ]
  · rw [hsupp, ha]
  · intro t ht
    obtain ⟨y, hy⟩ := hfit t ht
    exact ⟨y + q, Obtuse.translate_mem_hallAt hy q⟩

/-! ## Theorem 11.3.1 -/

/-- `sin(θ − ω) ≥ min(sin θ, cos(θ/2))` on `θ − ω ∈ [θ, (θ + π)/2]`, giving the bound
`1/sin(θ − ω) ≤ H(θ)` of Lemma 11.1.1. -/
theorem one_div_sin_le_hammersleyH (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hω0 : ω ≤ 0)
    (hω1 : (θ - π) / 2 < ω) : 1 / sin (θ - ω) ≤ hammersleyH θ := by
  have hpi := pi_pos
  obtain ⟨hb1, hb2⟩ := hammersleyH_bounds hθ0 hθ1
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases le_or_gt (θ - ω) (π / 2) with hle | hlt
  · have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith : θ ≤ θ - ω)
    exact (one_div_le_one_div_of_le hs0 h).trans hb1
  · have h : cos (θ / 2) ≤ sin (θ - ω) := by
      rw [← sin_pi_sub (θ - ω), ← sin_pi_div_two_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    exact (one_div_le_one_div_of_le hc2 h).trans hb2

/-- **Theorem 11.3.1**, upper half, for one moving sofa. -/
theorem volume_le_areaθ_of_isMovingSofa (h321 : Obtuse.Lem321) (h333 : Lem333)
    (h334 : Prop334b) (h561 : Lemma561Cap) (hcorner : CornerStep) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ π / 2) {K : Set ℝ²} (hK : IsBalancedMaxCapθ θ θ K) {s : Set ℝ²}
    {m : I → E(2)} (hm : IsMovingSofa θ s m) :
    volume s ≤ ENNReal.ofReal (areaθ θ θ K) := by
  have hpi := pi_pos
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  have hθπ : θ < π := by linarith
  obtain ⟨KH, hKH, -, hAH⟩ := h561 θ hθ0 hθ1
  have hHM : hammersleyH θ ≤ areaθ θ θ K := hAH.trans (thm663c θ θ K KH hs hK hKH)
  have hfull : ∀ S, IsStdSofa θ θ S → volume S ≤ ENNReal.ofReal (areaθ θ θ K) := fun S hS => by
    have h1 := (thm555b θ θ S hs hS).2.2
    have h2 := thm663c θ θ K _ hs hK (thm534 θ θ S hs hS)
    rw [← ENNReal.ofReal_toReal hS.isCompact.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  have hcs := hm.isCompact hθ0 hθπ
  have hfinite : volume s ≠ ⊤ := hcs.measure_lt_top.ne
  by_cases hsmall : volume s ≤ ENNReal.ofReal (hammersleyH θ)
  · exact hsmall.trans (ENNReal.ofReal_le_ofReal hHM)
  push Not at hsmall
  obtain ⟨hb1, hb2⟩ := hammersleyH_bounds hθ0 hθ1
  have hnot : ∀ c, c ≤ hammersleyH θ → volume s ≤ ENNReal.ofReal c → False := fun c hc h =>
    absurd (h.trans (ENNReal.ofReal_le_ofReal hc)) (not_le.2 hsmall)
  have hne := hm.isConnected.nonempty
  rcases h321 θ hθ0 hθπ s m hm with hI | hII | ⟨ω, hω, hΩ⟩
  · -- net rotation at least `θ`
    obtain ⟨q, hq⟩ := exists_translate_isStdSofa hs hI.1 hm.isConnected hI.2.1 hI.2.2
      (fun p hp => by
        rw [al_self, inner_u_pi_div_two]
        have := (supportFn_le_iff hI.1 hne _ _).2 fun p hp => by
          rw [inner_u_pi_div_two]; exact (hI.2.1 hp).2
        linarith [(hI.2.1 hp).1])
    rw [← volume_translate s q]
    exact hfull _ hq
  · -- pattern II: the time `(θ − π)/2` is available
    exfalso
    obtain ⟨y, hy⟩ := hII.2.2 ((θ - π) / 2) ⟨by linarith, by linarith⟩
    exact hnot _ hb2 (h333 θ hθ0 hθπ s y hII.1 hII.2.1 hy)
  · rcases le_or_gt ω 0 with hω0 | hω0
    · exfalso
      rcases le_or_gt ω ((θ - π) / 2) with hωb | hωb
      · obtain ⟨y, hy⟩ := hΩ.1.2.2 ((θ - π) / 2) (by
          rw [uIcc_of_ge hω0]; exact ⟨hωb, by linarith⟩)
        exact hnot _ hb2 (h333 θ hθ0 hθπ s y hΩ.1.1 hΩ.1.2.1 hy)
      · exact hnot _ (one_div_sin_le_hammersleyH hθ0 hθ1 hω0 hωb)
          (h334 θ ω hθ0 hθπ hω.1 hω.2 s hΩ)
    · -- `0 < ω < θ`
      have hsω : Setup θ ω := ⟨hθ0, hθ1, hω0, hω.2.le⟩
      obtain ⟨hstrip, hhstrip⟩ := hΩ.2
      obtain ⟨q, hq⟩ := exists_translate_isStdSofa hsω hΩ.1.1 hm.isConnected hΩ.1.2.1
        (fun t ht => hΩ.1.2.2 t (by rw [uIcc_of_le hω0.le]; exact ht))
        (fun p hp => by
          have := (supportFn_le_iff hΩ.1.1 hne _ _).2 fun p hp => (hhstrip hp).2
          linarith [(hhstrip hp).1])
      set S := (· + q) '' s with hS
      have hvol : volume S = volume s := volume_translate s q
      have hSf : volume S ≠ ⊤ := hvol ▸ hfinite
      have h1 := (thm555b θ ω S hsω hq).2.2
      obtain ⟨B, hB⟩ := thm663a θ ω hsω
      have h2 := thm663c θ ω B _ hsω hB (thm534 θ ω S hsω hq)
      have hHS : hammersleyH θ < (volume S).toReal := by
        rw [hvol]
        have hpos : 0 < 1 / sin θ := one_div_pos.2 (sin_pos_of_pos_of_lt_pi hθ0 hθπ)
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfinite).1 hsmall
      obtain ⟨S', hS', hBS'⟩ := hcorner θ ω B hω0 hω.2 hθ1 hB (by linarith)
      calc volume s = ENNReal.ofReal (volume S).toReal := by
            rw [ENNReal.ofReal_toReal hSf, hvol]
        _ ≤ ENNReal.ofReal (volume S').toReal :=
            ENNReal.ofReal_le_ofReal (h1.trans (h2.trans hBS'))
        _ = volume S' := ENNReal.ofReal_toReal hS'.isCompact.measure_lt_top.ne
        _ ≤ _ := hfull S' hS'

/-- **Theorem 11.3.1**, upper half: `µ(θ) ≤ A(K*)`. -/
theorem sofaConstantLeArea_of (h321 : Obtuse.Lem321) (h333 : Lem333) (h334 : Prop334b)
    (h561 : Lemma561Cap) (hcorner : CornerStep) : SofaConstantLeArea :=
  fun _ _ hθ0 hθ1 hK => iSup₂_le fun _ ⟨_, hm⟩ =>
    volume_le_areaθ_of_isMovingSofa h321 h333 h334 h561 hcorner hθ0 hθ1 hK hm

/-- **Theorem 11.3.1**, lower half: `A(K*) ≤ µ(θ)`, since `K* ∖ N(K*)` is a sofa rotating by
`θ` in standard position (Theorems 6.6.3(b), 5.5.5(a)) and hence a moving sofa
(Theorem 5.2.5). -/
theorem ofReal_areaθ_le_sofaConstant (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {K : Set ℝ²}
    (hK : IsBalancedMaxCapθ θ θ K) : ENNReal.ofReal (areaθ θ θ K) ≤ sofaConstant θ := by
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  obtain ⟨hstd, -, -, hvol⟩ := thm555a θ θ K hs hK.1 (thm663b θ θ K hs hK)
  rw [← hvol, ENNReal.ofReal_toReal hstd.isCompact.measure_lt_top.ne]
  exact hstd.volume_le_sofaConstant hs

/-- **Theorem 11.3.1** (reduction to monotone rotation): `µ(θ) = A(K*)`. -/
theorem thm1131_of (h321 : Obtuse.Lem321) (h333 : Lem333) (h334 : Prop334b)
    (h561 : Lemma561Cap) (hcorner : CornerStep) : Thm1131 :=
  fun θ K hθ0 hθ1 hK => le_antisymm
    (sofaConstantLeArea_of h321 h333 h334 h561 hcorner θ K hθ0 hθ1 hK)
    (ofReal_areaθ_le_sofaConstant hθ0 hθ1 hK)

end AngledSofa.Acute
