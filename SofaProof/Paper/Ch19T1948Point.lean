import SofaProof.Obtuse.PatternI.S1948Point

/-!
# Theorem 19.4.8 without condition (O): the pointwise count

This file starts the proof of **Theorem 19.4.8** (defect bound) as printed, with the overlap
term `|J|` and without the sufficient condition (O).

## The sets of the statement

* `deltaUpI θ K a b = Δ↑`: the part of `D = {A_z(a) > 0, B_z(b) > 0}` above the corner path,
  `z₂ > max_{[a, b]} q₂` (Lemma 19.4.6). The strict bound `z₂ > max_{[a, b]} q₂` is written as
  `q₂(t) < z₂` for all `t ∈ [a, b]`; `deltaUpI_eq_sSup` shows that this is the same set (the
  maximum exists because `q₂` is continuous).
* `setJI θ K a b = J = Δ↑ ∩ R_{B'} ∩ R_{D'} ∩ N(K)` (Theorem 19.4.8), where
  `R_{B'} = tailB θ a K` and `R_{D'} = tailD θ b K` are the tail regions of Section 19.2
  formed with the tail bodies `B'_K = B_K(a)`, `D'_K = D_K(b)` at the adapted cuts (the same
  sets `conv({X_α(·)} ∪ B_K) ∖ B_K` that represent `R_B`, `R_D` in the proof of `Thm1948O`).
* `setJwI θ K a b`: the same set with `R_{B'}`, `R_{D'}` in the wall form of Lemma 19.4.3
  (`tailB'`, `tailD'`); this is what the count produces. It lies in `setJI` under
  admissibility at the adapted cuts (`Ch19T1948Main.lean`).

## The count

The lemmas of `S1948Point.lean` take the hypothesis structure `Hyp1948`, which contains (O),
although only `coreD` uses it. The namespace `T1948` repeats them, with unchanged proofs, for
the structure `T1948.Hyp1948`, which is `Hyp1948` without (O). The only new step is
`T1948.coreD`: in the upper case the conclusion is `z ∈ Δ↑` instead of the exclusion of the
double count, and `T1948.count_comb` carries the indicator of `J` (with weight 2, since the
count is doubled).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## The sets `Δ↑` and `J` of Theorem 19.4.8 -/

/-- `Δ↑ = D ∩ {z₂ > max_{[a, b]} q₂}` with `D = {A_z(a) > 0, B_z(b) > 0}` (Lemma 19.4.6). -/
def deltaUpI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | 0 < wallAz θ K z a ∧ 0 < wallBz θ K z b ∧ ∀ t ∈ Icc a b, cornerH θ K t < z 1}

/-- The overlap set `J = Δ↑ ∩ R_{B'} ∩ R_{D'} ∩ N(K)` of **Theorem 19.4.8**, with the tail
regions `R_{B'} = conv({X_α(a)} ∪ B'_K) ∖ B'_K` and `R_{D'} = conv({X_β(b)} ∪ D'_K) ∖ D'_K`
at the adapted cuts `a = φ'`, `b = χ'`. -/
def setJI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  deltaUpI θ K a b ∩ tailB θ a K ∩ tailD θ b K ∩ nicheI θ K

/-- The overlap set with `R_{B'}`, `R_{D'}` in the wall form of Lemma 19.4.3. -/
def setJwI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  deltaUpI θ K a b ∩ (tailB' θ K a ∩ nicheI θ K) ∩ (tailD' θ K b ∩ nicheI θ K)

/-- The strict bound `z₂ > max_{[a, b]} q₂` in `Δ↑` is the bound `q₂(t) < z₂` on `[a, b]`. -/
theorem deltaUpI_eq_sSup {θ : ℝ} {K : Set ℝ²} {a b : ℝ} (hab : a ≤ b)
    (hq : ContinuousOn (cornerH θ K) (Icc a b)) :
    deltaUpI θ K a b = {z | 0 < wallAz θ K z a ∧ 0 < wallBz θ K z b ∧
      sSup (cornerH θ K '' Icc a b) < z 1} := by
  have hc : IsCompact (cornerH θ K '' Icc a b) := isCompact_Icc.image_of_continuousOn hq
  have hne : (cornerH θ K '' Icc a b).Nonempty := (nonempty_Icc.2 hab).image _
  ext z
  simp only [deltaUpI, mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h t ht => ?_⟩
  · obtain ⟨t, ht, he⟩ := hc.sSup_mem hne
    rw [← he]; exact h t ht
  · exact lt_of_le_of_lt (le_csSup hc.bddAbove (mem_image_of_mem _ ht)) h

namespace T1948

variable {θ : ℝ} {K : Set ℝ²}

/-- The hypotheses of **Theorem 19.4.8** used in the count: those of `Hyp1948` without the
overlap condition (O). -/
structure Hyp1948 (θ : ℝ) (K : Set ℝ²) (φ χ a b : ℝ) : Prop where
  hθ1 : π / 2 < θ
  hθπ : θ < π
  tight : IsTight θ K
  reg : IsRegularCapI θ K
  h11 : Lem1911 θ
  hφ : 0 < φ
  hφa : φ ≤ a
  hab : a < b
  hbχ : b ≤ χ
  hχ : χ < θ
  admA : AdmAl θ φ K
  admB : AdmBe θ χ K
  floor : ∀ t ∈ Icc φ χ, 0 ≤ cornerH θ K t
  top : ∀ t ∈ Icc a b, cornerH θ K t ≤ 1
  M : TwoTimeM θ K a b
  V : CondVI θ K a b
  Fneg : ∀ t ∈ Ico φ a, armF θ K t < 0
  Gneg : ∀ t ∈ Ioc b χ, armG θ K t < 0

/-! ## The tails (copied from `S1948Point.lean`) -/

/-- **The count of Lemma 19.4.4** (moving a cut). A point of `R_B` outside the exceptional set
lies in the lower fan between `φ` and `a` (an entry into a wedge before the new cut), or in
`R_{B'} ∩ N(K)` (an entry after the new cut), or is a passage counted by `n_B`. The point is
followed to the first zero `τ` of `A_z` after `φ`; there `z = q(τ) + μ v_α(τ)` and
`A_z'(τ) = sF(τ) + μ ≤ 0`. -/
theorem tailB_cases {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hz : z ∈ tailB θ φ K)
    (hg : Gen θ K φ χ a b z) :
    z ∈ lowB θ K φ a ∨ z ∈ tailB' θ K a ∩ nicheI θ K ∨ z ∈ penB θ K φ := by
  have hC := H.reg.isCap
  obtain ⟨hzK, hz1, hAφ, t0, ht0, hAt0⟩ :=
    tailB_sub H.hθ1 H.hθπ hC H.hφ (by linarith [H.hφa, H.hab, H.hbχ, H.hχ]) H.admA hz
  have hz1' : 0 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hg.z1)
  have hAφ' : 0 < wallAz θ K z φ := lt_of_le_of_ne hAφ (Ne.symm hg.Aφ)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ
  have hcont : ContinuousOn (wallAz θ K z) (Icc φ t0) :=
    (continuous_wallAz H.hθ1 H.hθπ hC.isCompact hC.nonempty z).continuousOn
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_first_zero ht0.1.le hcont hAφ' hAt0.le
  have hτI : τ ∈ Ioo 0 θ := ⟨by linarith [H.hφ, hτ.1], by linarith [hτ.2, ht0.2]⟩
  have hzeq : z = innerC θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫ • v (al θ τ) :=
    eq_add_v_al_of_wallAz hAτ
  set μ := ⟪z - innerC θ K τ, v (al θ τ)⟫ with hμ
  have hz1e : z 1 = cornerH θ K τ + μ * sin (θ - τ) := by
    conv_lhs => rw [hzeq]
    rw [add_v_al_one]; rfl
  have hBτ : wallBz θ K z τ = sin θ * μ := by
    conv_lhs => rw [hzeq]
    rw [wallBz_add_v_al]
  have hD : HasDerivAt (fun s => wallAz θ K z s) (sin θ * armF θ K τ + μ) τ :=
    hasDerivAt_wallAz_reg H.hθ1 H.hθπ H.reg z hτI
  have hDle : sin θ * armF θ K τ + μ ≤ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_left_lt hD hc).and (Ioo_mem_nhdsLT hτ.1)).exists
    rw [hAτ] at ht
    have := hpos t ⟨htI.1.le, htI.2⟩
    linarith
  have hDne : sin θ * armF θ K τ + μ ≠ 0 := by
    intro h0; apply hg.envA τ hτI
    conv_lhs => rw [hzeq]
    rw [show μ = -(sin θ * armF θ K τ) by linarith]
  have hDlt : sin θ * armF θ K τ + μ < 0 := lt_of_le_of_ne hDle hDne
  have hμ0 : μ ≠ 0 := by
    intro h0; apply hg.corner τ hτI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  have hs2 : 0 < sin (θ - τ) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hτI.2]) (by linarith [hτI.1, H.hθπ])
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · by_cases hτa : τ < a
    · left
      rw [hzeq]
      refine mem_fanA_slab ⟨hτ.1, hτa⟩ ?_ hμn
      rw [neg_div', div_lt_iff₀ hs2]
      linarith
    · push Not at hτa
      have haτ : a < τ := lt_of_le_of_ne hτa (fun h => hg.Aa (h ▸ hAτ))
      right; left
      have hAa : 0 < wallAz θ K z a := hpos a ⟨H.hφa, haτ⟩
      have hev := wedge_right_of_crossA H.hθ1 H.hθπ H.reg hτI hAτ
        (by rw [hBτ]; exact mul_neg_of_pos_of_neg hs hμn) hDlt
      obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT hτI.2)).exists
      have hA : wallAz θ K z t < 0 := ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 ht).1
      exact ⟨⟨hzK, hz1', hAa, t, ⟨haτ.trans htI.1, htI.2⟩, hA⟩,
        mem_niche_of_wedge ⟨by linarith [hτI.1, htI.1], htI.2.le⟩ ht⟩
  · right; right
    rw [hzeq]
    refine mem_fanA_slab ⟨hτ.1, hτI.2⟩ hμp ?_
    rw [armFc_eq ⟨hτI.1.le, hτI.2.le⟩]; linarith

/-- The reflection of `tailB_cases` (the reflected Lemma 19.4.4), following the last zero `σ`
of `B_z` before `χ`; there `z = q(σ) + λ v_β(σ)` and `B_z'(σ) = λ − sG(σ) ≥ 0`. -/
theorem tailD_cases {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hz : z ∈ tailD θ χ K)
    (hg : Gen θ K φ χ a b z) :
    z ∈ lowD θ K b χ ∨ z ∈ tailD' θ K b ∩ nicheI θ K ∨ z ∈ penD θ K χ := by
  have hC := H.reg.isCap
  obtain ⟨hzK, hz1, hBχ, t0, ht0, hBt0⟩ :=
    tailD_sub H.hθ1 H.hθπ hC (by linarith [H.hφ, H.hφa, H.hab, H.hbχ]) H.hχ H.admB hz
  have hz1' : 0 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hg.z1)
  have hBχ' : 0 < wallBz θ K z χ := lt_of_le_of_ne hBχ (Ne.symm hg.Bχ)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ
  have hcont : ContinuousOn (wallBz θ K z) (Icc t0 χ) :=
    (continuous_wallBz H.hθ1 H.hθπ hC.isCompact hC.nonempty z).continuousOn
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_last_zero ht0.2.le hcont hBt0.le hBχ'
  have hσI : σ ∈ Ioo 0 θ := ⟨by linarith [ht0.1, hσ.1], by linarith [hσ.2, H.hχ]⟩
  have hzeq : z = innerC θ K σ + ⟪z - innerC θ K σ, v (be σ)⟫ • v (be σ) :=
    eq_add_v_be_of_wallBz hBσ
  set l := ⟪z - innerC θ K σ, v (be σ)⟫ with hl
  have hz1e : z 1 = cornerH θ K σ - l * sin σ := by
    conv_lhs => rw [hzeq]
    rw [add_v_be_one]; rfl
  have hAσ : wallAz θ K z σ = -(sin θ * l) := by
    conv_lhs => rw [hzeq]
    rw [wallAz_add_v_be]
  have hD : HasDerivAt (fun s => wallBz θ K z s) (l - sin θ * armG θ K σ) σ :=
    hasDerivAt_wallBz_reg H.hθ1 H.hθπ H.reg z hσI
  have hDge : 0 ≤ l - sin θ * armG θ K σ := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_right_lt hD hc).and (Ioo_mem_nhdsGT hσ.2)).exists
    rw [hBσ] at ht
    have := hpos t ⟨htI.1, htI.2.le⟩
    linarith
  have hDne : l - sin θ * armG θ K σ ≠ 0 := by
    intro h0; apply hg.envB σ hσI
    conv_lhs => rw [hzeq]
    rw [show l = sin θ * armG θ K σ by linarith]
  have hDgt : 0 < l - sin θ * armG θ K σ := lt_of_le_of_ne hDge (Ne.symm hDne)
  have hl0 : l ≠ 0 := by
    intro h0; apply hg.corner σ hσI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  have hs1 : 0 < sin σ := sin_pos_of_pos_of_lt_pi hσI.1 (by linarith [hσI.2, H.hθπ])
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · right; right
    rw [hzeq]
    refine mem_fanB_slab ⟨by linarith [ht0.1, hσ.1], hσ.2⟩ ?_ hln
    rw [armGc_eq ⟨hσI.1.le, hσI.2.le⟩]; linarith
  · by_cases hbσ : b < σ
    · left
      rw [hzeq]
      refine mem_fanB_slab ⟨hbσ, hσ.2⟩ hlp ?_
      rw [lt_div_iff₀ hs1]
      linarith
    · push Not at hbσ
      have hσb : σ < b := lt_of_le_of_ne hbσ (fun h => hg.Bb (h ▸ hBσ))
      right; left
      have hBb : 0 < wallBz θ K z b := hpos b ⟨hσb, H.hbχ⟩
      have hev := wedge_left_of_crossB H.hθ1 H.hθπ H.reg hσI hBσ
        (by rw [hAσ]; nlinarith) hDgt
      obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT hσI.1)).exists
      have hB : wallBz θ K z t < 0 := ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 ht).2
      exact ⟨⟨hzK, hz1', hBb, t, ⟨htI.1, htI.2.trans hσb⟩, hB⟩,
        mem_niche_of_wedge ⟨htI.1.le, by linarith [htI.2, hσI.2]⟩ ht⟩

/-! ## The core -/

/-- A point of a wedge `W(t)`, `a ≤ t ≤ b`, above the floor lies in `K ∩ N(K)`, by
Lemma 19.4.7 with (H) and (V). -/
theorem mem_K_of_wedge {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b)
    {z : ℝ²} (hz : z ∈ wedgeS θ K t) (hz1 : 0 < z 1) : z ∈ K ∩ nicheI θ K := by
  have ht0 : 0 < t := by linarith [H.hφ, H.hφa, ht.1]
  have htθ : t < θ := by linarith [H.hbχ, H.hχ, ht.2]
  have hq := wedge_below H.hθ1 H.hθπ ⟨ht0.le, htθ.le⟩ hz
  refine ⟨wedge_sub_cap H.hθ1 H.hθπ H.h11 H.tight H.reg ht0 htθ (by linarith) (H.top t ht)
    (H.V t ht).1 (H.V t ht).2 hz hz1, mem_niche_of_wedge ⟨ht0.le, htθ.le⟩ hz⟩

theorem triW_sub {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    triW θ K t ⊆ K ∩ nicheI θ K := fun _ hz => mem_K_of_wedge H ht hz.1 hz.2

/-- Common data at a zero `τ ∈ (0, θ)` of `A_z`: `z = q(τ) + μ v_α(τ)`. -/
theorem alpha_zero_data {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} {τ : ℝ}
    (hτI : τ ∈ Ioo 0 θ) (hAτ : wallAz θ K z τ = 0) (hg : Gen θ K φ χ a b z) :
    ∃ μ : ℝ, ⟪z - innerC θ K τ, v (al θ τ)⟫ = μ ∧
      z = innerC θ K τ + μ • v (al θ τ) ∧ z 1 = cornerH θ K τ + μ * sin (θ - τ) ∧
      wallBz θ K z τ = sin θ * μ ∧ μ ≠ 0 ∧ sin θ * armF θ K τ + μ ≠ 0 ∧
      HasDerivAt (fun s => wallAz θ K z s) (sin θ * armF θ K τ + μ) τ := by
  have hzeq : z = innerC θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫ • v (al θ τ) :=
    eq_add_v_al_of_wallAz hAτ
  refine ⟨⟪z - innerC θ K τ, v (al θ τ)⟫, rfl, hzeq, ?_, ?_, ?_, ?_,
    hasDerivAt_wallAz_reg H.hθ1 H.hθπ H.reg z hτI⟩
  · conv_lhs => rw [hzeq]
    rw [add_v_al_one]; rfl
  · conv_lhs => rw [hzeq]
    rw [wallBz_add_v_al]
  · intro h0; apply hg.corner τ hτI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  · intro h0; apply hg.envA τ hτI
    conv_lhs => rw [hzeq]
    rw [show ⟪z - innerC θ K τ, v (al θ τ)⟫ = -(sin θ * armF θ K τ) by linarith]

/-- Common data at a zero `σ ∈ (0, θ)` of `B_z`: `z = q(σ) + λ v_β(σ)`. -/
theorem beta_zero_data {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} {σ : ℝ}
    (hσI : σ ∈ Ioo 0 θ) (hBσ : wallBz θ K z σ = 0) (hg : Gen θ K φ χ a b z) :
    ∃ l : ℝ, ⟪z - innerC θ K σ, v (be σ)⟫ = l ∧
      z = innerC θ K σ + l • v (be σ) ∧ z 1 = cornerH θ K σ - l * sin σ ∧
      wallAz θ K z σ = -(sin θ * l) ∧ l ≠ 0 ∧ l - sin θ * armG θ K σ ≠ 0 ∧
      HasDerivAt (fun s => wallBz θ K z s) (l - sin θ * armG θ K σ) σ := by
  have hzeq : z = innerC θ K σ + ⟪z - innerC θ K σ, v (be σ)⟫ • v (be σ) :=
    eq_add_v_be_of_wallBz hBσ
  refine ⟨⟪z - innerC θ K σ, v (be σ)⟫, rfl, hzeq, ?_, ?_, ?_, ?_,
    hasDerivAt_wallBz_reg H.hθ1 H.hθπ H.reg z hσI⟩
  · conv_lhs => rw [hzeq]
    rw [add_v_be_one]; rfl
  · conv_lhs => rw [hzeq]
    rw [wallAz_add_v_be]
  · intro h0; apply hg.corner σ hσI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  · intro h0; apply hg.envB σ hσI
    conv_lhs => rw [hzeq]
    rw [show ⟪z - innerC θ K σ, v (be σ)⟫ = sin θ * armG θ K σ by linarith]

theorem Hyp1948.a_pos {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : 0 < a := by
  linarith [H.hφ, H.hφa]

theorem Hyp1948.b_lt {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : b < θ := by
  linarith [H.hbχ, H.hχ]

theorem Hyp1948.sin_pos {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ

theorem Hyp1948.mem_Ioo {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    t ∈ Ioo 0 θ := ⟨by linarith [H.a_pos, ht.1], by linarith [H.b_lt, ht.2]⟩

theorem Hyp1948.contA {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) (z : ℝ²) (s : Set ℝ) :
    ContinuousOn (wallAz θ K z) s :=
  (continuous_wallAz H.hθ1 H.hθπ H.reg.isCap.isCompact H.reg.isCap.nonempty z).continuousOn

theorem Hyp1948.contB {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) (z : ℝ²) (s : Set ℝ) :
    ContinuousOn (wallBz θ K z) s :=
  (continuous_wallBz H.hθ1 H.hθπ H.reg.isCap.isCompact H.reg.isCap.nonempty z).continuousOn

theorem mem_upA {φ χ a b Y : ℝ} (H : Hyp1948 θ K φ χ a b) {τ μ : ℝ} (hτ : τ ∈ Icc a b)
    (hμ : 0 < μ) (hz : cornerH θ K τ + μ * sin (θ - τ) < Y) :
    innerC θ K τ + μ • v (al θ τ) ∈ upA θ K a b Y := by
  have hτI := H.mem_Ioo hτ
  have hs2 : 0 < sin (θ - τ) := sin_pos_of_pos_of_lt_pi (by linarith [hτI.2]) (by linarith [hτI.1, H.hθπ])
  refine mem_fanA_slab hτ hμ ?_
  rw [lt_div_iff₀ hs2]; linarith

theorem mem_upB {φ χ a b Y : ℝ} (H : Hyp1948 θ K φ χ a b) {σ l : ℝ} (hσ : σ ∈ Icc a b)
    (hl : l < 0) (hz : cornerH θ K σ - l * sin σ < Y) :
    innerC θ K σ + l • v (be σ) ∈ upB θ K a b Y := by
  have hσI := H.mem_Ioo hσ
  have hs1 : 0 < sin σ := sin_pos_of_pos_of_lt_pi hσI.1 (by linarith [hσI.2, H.hθπ])
  refine mem_fanB_slab hσ ?_ hl
  rw [div_lt_iff₀ hs1]; linarith

/-- Lemma 19.4.3 on the core, for the `α`-wall: if `A_z(a) < 0 < A_z(b)`, the last zero `τ`
of `A_z` in `[a, b]` has `A_z'(τ) > 0`. If `z` lies above the corner of time `τ` it is in the
upper fan; otherwise it left a wedge `W(t)` just before `τ`, so it lies in `K ∩ N(K)` by
Lemma 19.4.7. -/
theorem coreA {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : ¬ 0 < wallAz θ K z a) (hAb : 0 < wallAz θ K z b) :
    z ∈ upA θ K a b Y ∨ z ∈ K ∩ nicheI θ K := by
  have hAa' : wallAz θ K z a < 0 := lt_of_le_of_ne (not_lt.1 hAa) hg.Aa
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_last_zero H.hab.le (H.contA z _) hAa'.le hAb
  have haτ : a < τ := lt_of_le_of_ne hτ.1 (fun h => by rw [← h] at hAτ; linarith)
  have hτab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.le⟩
  have hτI := H.mem_Ioo hτab
  obtain ⟨μ, hμd, hzeq, hz1e, hBτ, hμ0, hDne, hD⟩ := alpha_zero_data H hτI hAτ hg
  have hDge : 0 ≤ sin θ * armF θ K τ + μ := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_right_lt hD hc).and (Ioo_mem_nhdsGT hτ.2)).exists
    rw [hAτ] at ht
    have := hpos t ⟨htI.1, htI.2.le⟩
    linarith
  have hDgt := lt_of_le_of_ne hDge (Ne.symm hDne)
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · right
    have hev := wedge_left_of_crossA H.hθ1 H.hθπ H.reg hτI hAτ
      (by rw [hBτ]; exact mul_neg_of_pos_of_neg H.sin_pos hμn) (by rw [hμd]; exact hDgt)
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT haτ)).exists
    exact mem_K_of_wedge H ⟨htI.1.le, by linarith [htI.2, hτ.2]⟩ ht hzb.2.2.1
  · left
    rw [hzeq]
    exact mem_upA H hτab hμp (by rw [← hz1e]; exact hzb.2.2.2)

/-- The reflection of `coreA` for the `β`-wall: if `B_z(b) < 0 < B_z(a)`, follow the first
zero of `B_z` in `[a, b]`. -/
theorem coreB {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hBb : ¬ 0 < wallBz θ K z b) (hBa : 0 < wallBz θ K z a) :
    z ∈ upB θ K a b Y ∨ z ∈ K ∩ nicheI θ K := by
  have hBb' : wallBz θ K z b < 0 := lt_of_le_of_ne (not_lt.1 hBb) hg.Bb
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_first_zero H.hab.le (H.contB z _) hBa hBb'.le
  have hσb : σ < b := lt_of_le_of_ne hσ.2 (fun h => by rw [h] at hBσ; linarith)
  have hσab : σ ∈ Icc a b := ⟨hσ.1.le, hσ.2⟩
  have hσI := H.mem_Ioo hσab
  obtain ⟨l, hld, hzeq, hz1e, hAσ, hl0, hDne, hD⟩ := beta_zero_data H hσI hBσ hg
  have hDle : l - sin θ * armG θ K σ ≤ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_left_lt hD hc).and (Ioo_mem_nhdsLT hσ.1)).exists
    rw [hBσ] at ht
    have := hpos t ⟨htI.1.le, htI.2⟩
    linarith
  have hDlt := lt_of_le_of_ne hDle hDne
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · left
    rw [hzeq]
    exact mem_upB H hσab hln (by rw [← hz1e]; exact hzb.2.2.2)
  · right
    have hev := wedge_right_of_crossB H.hθ1 H.hθπ H.reg hσI hBσ
      (by rw [hAσ]; nlinarith [H.sin_pos]) (by rw [hld]; exact hDlt)
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT hσb)).exists
    exact mem_K_of_wedge H ⟨by linarith [htI.1, hσ.1], htI.2.le⟩ ht hzb.2.2.1

/-- The mixed region of Lemma 19.4.5: if `A_z(a) < 0 < A_z(b)` and `B_z(b) > 0`, then `z` lies
in one of the two upper fans. -/
theorem mixA {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : ¬ 0 < wallAz θ K z a) (hBb : 0 < wallBz θ K z b)
    (hAb : 0 < wallAz θ K z b) : z ∈ upA θ K a b Y ∨ z ∈ upB θ K a b Y := by
  have hAa' : wallAz θ K z a < 0 := lt_of_le_of_ne (not_lt.1 hAa) hg.Aa
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_last_zero H.hab.le (H.contA z _) hAa'.le hAb
  have hτab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.le⟩
  have hτI := H.mem_Ioo hτab
  obtain ⟨μ, -, hzeq, hz1e, hBτ, hμ0, -, -⟩ := alpha_zero_data H hτI hAτ hg
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · right
    have hBτ' : wallBz θ K z τ < 0 := by rw [hBτ]; exact mul_neg_of_pos_of_neg H.sin_pos hμn
    obtain ⟨σ, hσ, hBσ, -⟩ := exists_last_zero hτ.2.le (H.contB z _) hBτ'.le hBb
    have hτσ : τ < σ := lt_of_le_of_ne hσ.1 (fun h => by rw [← h] at hBσ; linarith)
    have hσab : σ ∈ Icc a b := ⟨hτ.1.trans hσ.1, hσ.2.le⟩
    obtain ⟨l, -, hzeq', hz1e', hAσ, -, -, -⟩ := beta_zero_data H (H.mem_Ioo hσab) hBσ hg
    have hAσ' : 0 < wallAz θ K z σ := hpos σ ⟨hτσ, hσ.2.le⟩
    have hln : l < 0 := by rw [hAσ] at hAσ'; nlinarith [H.sin_pos]
    rw [hzeq']
    exact mem_upB H hσab hln (by rw [← hz1e']; exact hzb.2.2.2)
  · left
    rw [hzeq]
    exact mem_upA H hτab hμp (by rw [← hz1e]; exact hzb.2.2.2)

/-- The reflection of `mixA`: if `B_z(b) < 0 < B_z(a)` and `A_z(a) > 0`, then `z` lies in one of
the two upper fans. -/
theorem mixB {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : 0 < wallAz θ K z a) (hBb : ¬ 0 < wallBz θ K z b)
    (hBa : 0 < wallBz θ K z a) : z ∈ upA θ K a b Y ∨ z ∈ upB θ K a b Y := by
  have hBb' : wallBz θ K z b < 0 := lt_of_le_of_ne (not_lt.1 hBb) hg.Bb
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_first_zero H.hab.le (H.contB z _) hBa hBb'.le
  have hσab : σ ∈ Icc a b := ⟨hσ.1.le, hσ.2⟩
  have hσI := H.mem_Ioo hσab
  obtain ⟨l, -, hzeq, hz1e, hAσ, hl0, -, -⟩ := beta_zero_data H hσI hBσ hg
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · right
    rw [hzeq]
    exact mem_upB H hσab hln (by rw [← hz1e]; exact hzb.2.2.2)
  · left
    have hAσ' : wallAz θ K z σ < 0 := by rw [hAσ]; nlinarith [H.sin_pos]
    obtain ⟨τ, hτ, hAτ, -⟩ := exists_first_zero hσ.1.le (H.contA z _) hAa hAσ'.le
    have hτσ : τ < σ := lt_of_le_of_ne hτ.2 (fun h => by rw [h] at hAτ; linarith)
    have hτab : τ ∈ Icc a b := ⟨hτ.1.le, hτσ.le.trans hσ.2⟩
    obtain ⟨μ, -, hzeq', hz1e', hBτ, -, -, -⟩ := alpha_zero_data H (H.mem_Ioo hτab) hAτ hg
    have hBτ' : 0 < wallBz θ K z τ := hpos τ ⟨hτ.1.le, hτσ⟩
    have hμp : 0 < μ := by rw [hBτ] at hBτ'; nlinarith [H.sin_pos]
    rw [hzeq']
    exact mem_upA H hτab hμp (by rw [← hz1e']; exact hzb.2.2.2)

/-- **The region `D` of Lemma 19.4.6 without (O)** (proof of Theorem 19.4.8). If `A_z(a) > 0`
and `B_z(b) > 0`, then either `z ∈ Δ↑`, or `z` lies below the corner path, where `A_z(b) < 0`
and `B_z(a) < 0`. -/
theorem coreD {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hAa : 0 < wallAz θ K z a)
    (hBb : 0 < wallBz θ K z b) :
    z ∈ deltaUpI θ K a b ∨ (¬ 0 < wallAz θ K z b ∧ ¬ 0 < wallBz θ K z a) := by
  have hθ0 : 0 < θ := by linarith [pi_pos, H.hθ1]
  rcases D_split hθ0 H.hθπ H.a_pos H.hab.le H.b_lt H.M hAa hBb with ⟨-, hup⟩ | ⟨-, hlow⟩
  · exact Or.inl ⟨hAa, hBb, hup⟩
  · right
    constructor
    · exact not_lt.2 (wallAz_neg_of_low (H.mem_Ioo ⟨H.hab.le, le_rfl⟩) H.hθπ hBb.le
        (hlow b ⟨H.hab.le, le_rfl⟩)).le
    · exact not_lt.2 (wallBz_neg_of_low (H.mem_Ioo ⟨le_rfl, H.hab.le⟩) H.hθπ hAa.le
        (hlow a ⟨le_rfl, H.hab.le⟩)).le

/-- The combinatorial core of the count, with the overlap indicator `j = 1_J`: the double
count of the two tails above the core (the case excluded by (O) in `count_comb`) is paid
for by `2 j`. -/
theorem count_comb (r d αb tb βa ta αa ua βb ub kn j : ℕ) (hr : r ≤ 1) (hd : d ≤ 1)
    (hαb : αb ≤ 1) (_htb : tb ≤ 1) (hβa : βa ≤ 1) (_hta : ta ≤ 1) (hαa : αa ≤ 1) (hua : ua ≤ 1)
    (hβb : βb ≤ 1) (hub : ub ≤ 1) (hkn : kn ≤ 1)
    (h1 : r ≤ αa) (h2 : r ≤ kn) (h3 : d ≤ βb) (h4 : d ≤ kn) (h5 : ta ≤ kn) (h6 : tb ≤ kn)
    (h7 : ta + αa ≤ 1) (h8 : ta + βa ≤ 1) (h9 : tb + αb ≤ 1) (h10 : tb + βb ≤ 1)
    (h11 : αa = 1 ∨ αb = 0 ∨ 1 ≤ ua + kn) (h12 : βb = 1 ∨ βa = 0 ∨ 1 ≤ ub + kn)
    (h13 : αa = 1 ∨ βb = 0 ∨ αb = 0 ∨ 1 ≤ ua + ub)
    (h14 : αa = 0 ∨ βb = 1 ∨ βa = 0 ∨ 1 ≤ ua + ub)
    (h15 : αa = 0 ∨ βb = 0 ∨ r = 0 ∨ d = 0 ∨ (αb = 0 ∧ βa = 0) ∨ j = 1) :
    2 * r + 2 * d + αb + tb + βa + ta ≤ αa + ua + βb + ub + 2 * kn + 2 * j := by
  omega

end T1948

end AngledSofa.Obtuse.PatternI
