import SofaProof.Obtuse.PatternII.Frame

/-!
# Pattern II: data, caps and niches (Definition 17.1.2, Lemma 17.1.3, Definitions 17.2.2,
17.2.3)

All sets are in the centered strip `H` (`Hc`).

## Main definitions

* `dataA K θ t = sup_K e₁(t) · z`, `dataB K t = sup_K e₂(t) · z` (the data);
* `yII` (outer corner `y = (a v₂ − b v₁)/s`) and `qII = y − w` (inner corner);
* `capII θ S` (the cap `K(S)`), `IsCapII θ K` (a cap), `nicheII K θ` (the niche `N(K)`),
  `areaII K θ = |K ∖ N(K)|`, `IsFullHeight K`;
* `CondC K θ` (Condition (C), Definition 17.2.2);
* `xK K h` (the right boundary) and `QII K θ` (the signed area (17.4), Definition 17.2.3);
* `capT θ = K(T_θ)` (the teardrop cap).

## Main results

* `subset_LII_qII`, `subset_capII_sdiff_nicheII`: **Lemma 17.1.3(a)**.
* `dataA_capII`, `dataB_capII`, `isCapII_capII`, `isFullHeight_capII`: **Lemma 17.1.3(b)**.
* `dataA_translate`, `qII_translate`, `nicheII_translate`: data, corners and niches move with
  the set.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## Definitions -/

/-- `v₁(t) = u_{π−γ+t}` (Section 17.1). -/
def v1 (θ t : ℝ) : ℝ² := u (θ + t)

/-- `v₂(t) = u_t` (Section 17.1). -/
def v2 (t : ℝ) : ℝ² := u t

/-- The datum `a(t) = sup_K e₁(t) · z` (Definition 17.1.2). -/
def dataA (K : Set ℝ²) (θ t : ℝ) : ℝ := sSup ((fun z => ⟪z, e1 θ t⟫) '' K)

/-- The datum `b(t) = sup_K e₂(t) · z` (Definition 17.1.2). -/
def dataB (K : Set ℝ²) (t : ℝ) : ℝ := sSup ((fun z => ⟪z, e2 t⟫) '' K)

/-- The outer corner `y = (a v₂ − b v₁)/s` (Definition 17.1.2). -/
def yII (K : Set ℝ²) (θ t : ℝ) : ℝ² := (sin θ)⁻¹ • (dataA K θ t • v2 t - dataB K t • v1 θ t)

/-- The inner corner `q = y − w` (Definition 17.1.2). -/
def qII (K : Set ℝ²) (θ t : ℝ) : ℝ² := yII K θ t - wII θ t

/-- The cap `K(S) = H ∩ ⋂_t {e₁ · z ≤ a(t), e₂ · z ≤ b(t)}` (Definition 17.1.2). -/
def capII (θ : ℝ) (S : Set ℝ²) : Set ℝ² :=
  Hc ∩ ⋂ t ∈ Icc 0 (π - θ), {z | ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧ ⟪z, e2 t⟫ ≤ dataB S t}

/-- A cap (Definition 17.1.2): a nonempty closed convex subset of `H`, bounded on the right, cut
out by its own data. -/
structure IsCapII (θ : ℝ) (K : Set ℝ²) : Prop where
  isClosed : IsClosed K
  convex : Convex ℝ K
  nonempty : K.Nonempty
  subset : K ⊆ Hc
  bddAbove : BddAbove ((fun z : ℝ² => z 0) '' K)
  eq_capII : K = capII θ K

/-- The niche `N(K) = H ∩ ⋃_{0<t<γ} W(t, q_K(t))` (Definition 17.1.2). -/
def nicheII (K : Set ℝ²) (θ : ℝ) : Set ℝ² :=
  Hc ∩ ⋃ t ∈ Ioo 0 (π - θ), WII θ t (qII K θ t)

/-- `A(K) = |K ∖ N(K)|` (Definition 17.1.2). -/
def areaII (K : Set ℝ²) (θ : ℝ) : ℝ≥0∞ := volume (K \ nicheII K θ)

/-- A cap of full height meets both lines `z₂ = ±1/2` (Definition 17.1.2). -/
def IsFullHeight (K : Set ℝ²) : Prop := (∃ z ∈ K, z 1 = 1 / 2) ∧ ∃ z ∈ K, z 1 = -(1 / 2)

/-- **Condition (C)** (Definition 17.2.2): `q(t) ∈ K` whenever `|q₂(t)| < 1/2`. -/
def CondC (K : Set ℝ²) (θ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (π - θ), |qII K θ t 1| < 1 / 2 → qII K θ t ∈ K

/-- The right boundary `x_K(h) = max {x : (x, h) ∈ K}` (Definition 17.2.3). -/
def xK (K : Set ℝ²) (h : ℝ) : ℝ := sSup {x | !₂[x, h] ∈ K}

/-- **The signed area** `Q_II(K) = ∫ x_K(h) dh + ∫ q₁ q₂′ dt` ((17.4), Definition 17.2.3). -/
def QII (K : Set ℝ²) (θ : ℝ) : ℝ :=
  (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
    ∫ t in (0 : ℝ)..(π - θ), qII K θ t 0 * deriv (fun t => qII K θ t 1) t

/-- The teardrop cap `K_T = K(T_θ)` (Proposition 17.6.1). -/
def capT (θ : ℝ) : Set ℝ² := capII θ (teardrop θ)

/-! ## The corners -/

theorem inner_v2_e1 (θ t : ℝ) : ⟪v2 t, e1 θ t⟫ = sin θ := by
  rw [v2, e1, inner_u_u_eq_cos, show t - (π / 2 - (π - θ) + t) = π / 2 - θ by ring, cos_pi_div_two_sub]

theorem inner_v1_e1 (θ t : ℝ) : ⟪v1 θ t, e1 θ t⟫ = 0 := by
  rw [v1, e1, inner_u_u_eq_cos, show θ + t - (π / 2 - (π - θ) + t) = π / 2 by ring, cos_pi_div_two]

theorem inner_v2_e2 (t : ℝ) : ⟪v2 t, e2 t⟫ = 0 := by
  rw [v2, e2, inner_u_u_eq_cos, show t - (t - π / 2) = π / 2 by ring, cos_pi_div_two]

theorem inner_v1_e2 (θ t : ℝ) : ⟪v1 θ t, e2 t⟫ = -sin θ := by
  rw [v1, e2, inner_u_u_eq_cos, show θ + t - (t - π / 2) = θ + π / 2 by ring, cos_add_pi_div_two]

/-- `e₁ · y = a`. -/
theorem inner_yII_e1 {θ : ℝ} (hs : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    ⟪yII K θ t, e1 θ t⟫ = dataA K θ t := by
  rw [yII, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_v2_e1, inner_v1_e1]
  field_simp
  ring

/-- `e₂ · y = b`. -/
theorem inner_yII_e2 {θ : ℝ} (hs : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    ⟪yII K θ t, e2 t⟫ = dataB K t := by
  rw [yII, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_v2_e2, inner_v1_e2]
  field_simp
  ring

theorem inner_sub_qII_e1 {θ : ℝ} (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ)
    (z : ℝ²) : ⟪z - qII K θ t, e1 θ t⟫ = ⟪z, e1 θ t⟫ - dataA K θ t + 1 := by
  rw [qII, inner_sub_left, inner_sub_left, inner_yII_e1 hs, inner_wII_e1 hc]; ring

theorem inner_sub_qII_e2 {θ : ℝ} (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ)
    (z : ℝ²) : ⟪z - qII K θ t, e2 t⟫ = ⟪z, e2 t⟫ - dataB K t + 1 := by
  rw [qII, inner_sub_left, inner_sub_left, inner_yII_e2 hs, inner_wII_e2 hc]; ring

/-! ## Data of bounded sets -/

theorem le_dataA {K : Set ℝ²} {θ t : ℝ} (hb : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K))
    {z : ℝ²} (hz : z ∈ K) : ⟪z, e1 θ t⟫ ≤ dataA K θ t :=
  le_csSup hb ⟨z, hz, rfl⟩

theorem le_dataB {K : Set ℝ²} {t : ℝ} (hb : BddAbove ((fun z => ⟪z, e2 t⟫) '' K))
    {z : ℝ²} (hz : z ∈ K) : ⟪z, e2 t⟫ ≤ dataB K t :=
  le_csSup hb ⟨z, hz, rfl⟩

theorem bddAbove_inner_of_isCompact {K : Set ℝ²} (hK : IsCompact K) (e : ℝ²) :
    BddAbove ((fun z => ⟪z, e⟫) '' K) :=
  (hK.image (by fun_prop)).bddAbove

/-- The data of a translate. -/
theorem dataA_translate {K : Set ℝ²} {θ t : ℝ} (hne : K.Nonempty)
    (hb : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K)) (v : ℝ²) :
    dataA ((· + v) '' K) θ t = dataA K θ t + ⟪v, e1 θ t⟫ := by
  rw [dataA, dataA, image_image, ← OrderIso.addRight_apply ⟪v, e1 θ t⟫ (sSup _),
    (OrderIso.addRight _).map_csSup' (hne.image _) hb, image_image]
  congr 1
  funext z
  simp [inner_add_left]

theorem dataB_translate {K : Set ℝ²} {t : ℝ} (hne : K.Nonempty)
    (hb : BddAbove ((fun z => ⟪z, e2 t⟫) '' K)) (v : ℝ²) :
    dataB ((· + v) '' K) t = dataB K t + ⟪v, e2 t⟫ := by
  rw [dataB, dataB, image_image, ← OrderIso.addRight_apply ⟪v, e2 t⟫ (sSup _),
    (OrderIso.addRight _).map_csSup' (hne.image _) hb, image_image]
  congr 1
  funext z
  simp [inner_add_left]

/-- A point is determined by its projections on `e₁(t)` and `e₂(t)`. -/
theorem eq_of_inner_e1_e2 {θ t : ℝ} (hs : sin θ ≠ 0) {p p' : ℝ²}
    (h1 : ⟪p, e1 θ t⟫ = ⟪p', e1 θ t⟫) (h2 : ⟪p, e2 t⟫ = ⟪p', e2 t⟫) : p = p' := by
  rw [inner_eq, inner_eq, e1_zero, e1_one] at h1
  rw [inner_eq, inner_eq, e2_zero, e2_one] at h2
  have hθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [show θ = θ + t - t by ring, sin_sub]; ring_nf
  have e0 : (p 0 - p' 0) * sin θ = 0 := by
    rw [hθ]; linear_combination cos t * h1 - cos (θ + t) * h2
  have e1' : (p 1 - p' 1) * sin θ = 0 := by
    rw [hθ]; linear_combination sin t * h1 - sin (θ + t) * h2
  ext i; fin_cases i
  · have := (mul_eq_zero.1 e0).resolve_right hs; simp; linarith
  · have := (mul_eq_zero.1 e1').resolve_right hs; simp; linarith

/-- The outer corner of the translate by `v` is `y + v`. -/
theorem yII_translate {K : Set ℝ²} {θ t : ℝ} (hs : sin θ ≠ 0) (hne : K.Nonempty)
    (hbA : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K)) (hbB : BddAbove ((fun z => ⟪z, e2 t⟫) '' K))
    (v : ℝ²) : yII ((· + v) '' K) θ t = yII K θ t + v := by
  refine eq_of_inner_e1_e2 hs (t := t) ?_ ?_
  · rw [inner_add_left, inner_yII_e1 hs, inner_yII_e1 hs, dataA_translate hne hbA]
  · rw [inner_add_left, inner_yII_e2 hs, inner_yII_e2 hs, dataB_translate hne hbB]

/-! ## Lemma 17.1.3(a), (b) -/

variable {θ : ℝ}

/-- A set of pattern II in `H` is bounded in the directions `e₁, e₂` by its own corners. -/
theorem pattern_bdd {S : Set ℝ²} {t : ℝ} {q : ℝ²} (hq : S ⊆ LII θ t q) :
    BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧ BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := by
  refine ⟨⟨⟪q, e1 θ t⟫ + 1, ?_⟩, ⟨⟪q, e2 t⟫ + 1, ?_⟩⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;>
    have := mem_LII_iff.1 (hq hz) <;> simp only [inner_sub_left] at this <;> simp only <;> linarith [this.1, this.2.1]

/-- **Lemma 17.1.3(a)**, first part: `S ⊆ L(t, q(t))` for every `t ∈ [0, γ]`, where `q` is the
inner corner built from the data of `S`. -/
theorem subset_LII_qII (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {S : Set ℝ²} {t : ℝ} {q : ℝ²}
    (hq : S ⊆ LII θ t q) : S ⊆ LII θ t (qII S θ t) := by
  obtain ⟨hbA, hbB⟩ := pattern_bdd hq
  intro z hz
  rw [mem_LII_iff, inner_sub_qII_e1 hs hc, inner_sub_qII_e2 hs hc]
  have hA := le_dataA hbA hz
  have hB := le_dataB hbB hz
  refine ⟨by linarith, by linarith, ?_⟩
  -- the data are at most `e · q + 1`, so a point of the new wedge lies in the old one
  have hA' : dataA S θ t ≤ ⟪q, e1 θ t⟫ + 1 := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨z', hz', rfl⟩
      have := mem_LII_iff.1 (hq hz'); simp only [inner_sub_left] at this; linarith [this.1])
  have hB' : dataB S t ≤ ⟪q, e2 t⟫ + 1 := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨z', hz', rfl⟩
      have := mem_LII_iff.1 (hq hz'); simp only [inner_sub_left] at this; linarith [this.2.1])
  have := (mem_LII_iff.1 (hq hz)).2.2
  simp only [inner_sub_left] at this
  rcases this with h | h
  · left; linarith
  · right; linarith

theorem subset_capII {S : Set ℝ²} (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) : S ⊆ capII θ S := by
  intro z hz
  refine ⟨hH hz, mem_iInter₂.2 fun t ht => ⟨le_dataA (hb t ht).1 hz, le_dataB (hb t ht).2 hz⟩⟩

theorem capII_subset_halfplanes {S : Set ℝ²} {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) {z : ℝ²}
    (hz : z ∈ capII θ S) : ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧ ⟪z, e2 t⟫ ≤ dataB S t :=
  mem_iInter₂.1 hz.2 t ht

/-- **Lemma 17.1.3(b)**, data: `K(S)` has the data of `S`. -/
theorem dataA_capII {S : Set ℝ²} (hne : S.Nonempty) (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataA (capII θ S) θ t = dataA S θ t := by
  have hsub := subset_capII hH hb
  have hbK : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' capII θ S) :=
    ⟨dataA S θ t, by rintro _ ⟨z, hz, rfl⟩; exact (capII_subset_halfplanes ht hz).1⟩
  refine le_antisymm (csSup_le ((hne.mono hsub).image _) ?_) (csSup_le_csSup hbK (hne.image _)
    (image_mono hsub))
  rintro _ ⟨z, hz, rfl⟩
  exact (capII_subset_halfplanes ht hz).1

theorem dataB_capII {S : Set ℝ²} (hne : S.Nonempty) (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataB (capII θ S) t = dataB S t := by
  have hsub := subset_capII hH hb
  have hbK : BddAbove ((fun z => ⟪z, e2 t⟫) '' capII θ S) :=
    ⟨dataB S t, by rintro _ ⟨z, hz, rfl⟩; exact (capII_subset_halfplanes ht hz).2⟩
  refine le_antisymm (csSup_le ((hne.mono hsub).image _) ?_) (csSup_le_csSup hbK (hne.image _)
    (image_mono hsub))
  rintro _ ⟨z, hz, rfl⟩
  exact (capII_subset_halfplanes ht hz).2

theorem capII_congr {S S' : Set ℝ²} (hA : ∀ t ∈ Icc 0 (π - θ), dataA S θ t = dataA S' θ t)
    (hB : ∀ t ∈ Icc 0 (π - θ), dataB S t = dataB S' t) : capII θ S = capII θ S' := by
  unfold capII
  congr 1
  refine iInter₂_congr fun t ht => ?_
  rw [hA t ht, hB t ht]

theorem nicheII_congr {K K' : Set ℝ²} (hA : ∀ t ∈ Icc 0 (π - θ), dataA K θ t = dataA K' θ t)
    (hB : ∀ t ∈ Icc 0 (π - θ), dataB K t = dataB K' t) : nicheII K θ = nicheII K' θ := by
  unfold nicheII
  congr 1
  refine iUnion₂_congr fun t ht => ?_
  have ht' : t ∈ Icc 0 (π - θ) := Ioo_subset_Icc_self ht
  rw [qII, qII, yII, yII, hA t ht', hB t ht']

/-- The first coordinate is bounded above on `K(S)` (the wall `e₁(0)`, proof of
Lemma 17.1.3(b)). -/
theorem bddAbove_capII (hθ : 0 < sin θ) (hγ : 0 ≤ π - θ) (S : Set ℝ²) :
    BddAbove ((fun z : ℝ² => z 0) '' capII θ S) := by
  refine ⟨(dataA S θ 0 + 1 / 2 * |cos θ|) / sin θ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (capII_subset_halfplanes ⟨le_rfl, hγ⟩ hz).1
  rw [inner_eq, e1_zero, e1_one, add_zero] at h1
  obtain ⟨hl, hr⟩ := hz.1
  rw [le_div_iff₀ hθ]
  have : |z 1| ≤ 1 / 2 := abs_le.2 ⟨hl, hr⟩
  have h2 : z 1 * cos θ ≤ 1 / 2 * |cos θ| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
  linarith

theorem Hc_eq : Hc = hpLe (π / 2) (1 / 2) ∩ hpLe (-(π / 2)) (1 / 2) := by
  ext z
  simp only [Hc, hpLe, mem_inter_iff, mem_ofPred_eq, inner_eq,
    u_coord_zero, u_coord_one, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem capII_eq (θ : ℝ) (S : Set ℝ²) : capII θ S = Hc ∩ ⋂ t ∈ Icc 0 (π - θ),
    hpLe (π / 2 - (π - θ) + t) (dataA S θ t) ∩ hpLe (t - π / 2) (dataB S t) := by
  unfold capII
  congr 1

theorem isClosed_capII (S : Set ℝ²) : IsClosed (capII θ S) := by
  rw [capII_eq, Hc_eq]
  exact ((isClosed_hpLe _ _).inter (isClosed_hpLe _ _)).inter
    (isClosed_biInter fun _ _ => (isClosed_hpLe _ _).inter (isClosed_hpLe _ _))

theorem convex_capII (S : Set ℝ²) : Convex ℝ (capII θ S) := by
  rw [capII_eq, Hc_eq]
  exact ((convex_hpLe _ _).inter (convex_hpLe _ _)).inter
    (convex_iInter₂ fun _ _ => (convex_hpLe _ _).inter (convex_hpLe _ _))

/-- **Lemma 17.1.3(b)**: `K(S)` is a cap. -/
theorem isCapII_capII (hθ : 0 < sin θ) (hγ : 0 ≤ π - θ) {S : Set ℝ²} (hne : S.Nonempty)
    (hH : S ⊆ Hc) (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) : IsCapII θ (capII θ S) where
  isClosed := isClosed_capII S
  convex := convex_capII S
  nonempty := hne.mono (subset_capII hH hb)
  subset := inter_subset_left
  bddAbove := bddAbove_capII hθ hγ S
  eq_capII := (capII_congr (fun _ ht => dataA_capII hne hH hb ht)
    (fun _ ht => dataB_capII hne hH hb ht)).symm

/-- **Lemma 17.1.3(b)**, height: if `S` meets both lines, `K(S)` has full height. -/
theorem isFullHeight_capII {S : Set ℝ²} (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S))
    (h₁ : ∃ z ∈ S, z 1 = 1 / 2) (h₂ : ∃ z ∈ S, z 1 = -(1 / 2)) : IsFullHeight (capII θ S) := by
  obtain ⟨z₁, hz₁, e₁⟩ := h₁
  obtain ⟨z₂, hz₂, e₂⟩ := h₂
  exact ⟨⟨z₁, subset_capII hH hb hz₁, e₁⟩, ⟨z₂, subset_capII hH hb hz₂, e₂⟩⟩

/-- **Lemma 17.1.3(a)**: a nonempty compact set of pattern II in `H` lies in `K(S) ∖ N(K(S))`. -/
theorem subset_capII_sdiff_nicheII (hθ : 0 < sin θ) (hc : 1 + cos θ ≠ 0) {S : Set ℝ²}
    (hne : S.Nonempty) (hH : S ⊆ Hc) (hL : ∀ t ∈ Icc 0 (π - θ), ∃ q, S ⊆ LII θ t q) :
    S ⊆ capII θ S \ nicheII (capII θ S) θ := by
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t ht =>
    let ⟨_, hq⟩ := hL t ht; pattern_bdd hq
  have hN : nicheII (capII θ S) θ = nicheII S θ :=
    nicheII_congr (fun t ht => dataA_capII hne hH hb ht) (fun t ht => dataB_capII hne hH hb ht)
  intro z hz
  refine ⟨subset_capII hH hb hz, ?_⟩
  rw [hN]
  rintro ⟨-, hz'⟩
  obtain ⟨t, ht, hW⟩ := mem_iUnion₂.1 hz'
  obtain ⟨q, hq⟩ := hL t (Ioo_subset_Icc_self ht)
  have := subset_LII_qII hθ.ne' hc hq hz
  exact this.2 hW

/-! ## Translates -/

/-- A cap is bounded in the directions of its walls. -/
theorem IsCapII.bdd {K : Set ℝ²} (hK : IsCapII θ K) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K) ∧ BddAbove ((fun z => ⟪z, e2 t⟫) '' K) := by
  refine ⟨⟨dataA K θ t, ?_⟩, ⟨dataB K t, ?_⟩⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;>
    have := capII_subset_halfplanes ht (hK.eq_capII ▸ hz : z ∈ capII θ K)
  exacts [this.1, this.2]

theorem qII_translate {K : Set ℝ²} {t : ℝ} (hs : sin θ ≠ 0) (hne : K.Nonempty)
    (hbA : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K)) (hbB : BddAbove ((fun z => ⟪z, e2 t⟫) '' K))
    (v : ℝ²) : qII ((· + v) '' K) θ t = qII K θ t + v := by
  rw [qII, qII, yII_translate hs hne hbA hbB]; abel

/-- The niche of a horizontal translate is the translate of the niche. -/
theorem nicheII_translate {K : Set ℝ²} (hs : sin θ ≠ 0) (hne : K.Nonempty)
    (hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' K)) {v : ℝ²} (hv : v 1 = 0) :
    nicheII ((· + v) '' K) θ = (· + v) '' nicheII K θ := by
  ext z
  conv_rhs => rw [image_add_right, mem_preimage]
  simp only [nicheII, mem_inter_iff, mem_iUnion, exists_prop, WII, mem_ofPred_eq, Hc]
  have key : ∀ t ∈ Ioo 0 (π - θ), z - qII ((· + v) '' K) θ t = z + -v - qII K θ t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [qII_translate hs hne (hb t ht').1 (hb t ht').2]; abel
  have h1 : (z + -v) 1 = z 1 := by simp [hv]
  rw [h1]
  refine and_congr Iff.rfl ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, ?_⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, ?_⟩⟩
  · rwa [← key t ht]
  · rwa [key t ht]

end AngledSofa.Obtuse
