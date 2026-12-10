import SofaProof.Obtuse.PatternII.Caps
import SofaProof.Obtuse.PartialII.Result

/-!
# Chapter 18: the reduced frame and `ϰ`-caps

The reflection `ϱ(z₁, z₂) = (z₁, −z₂)` and the reduction to the family `U_ϰ`
(Definition 18.2.1, Lemma 18.2.2(a)); `ϰ`-caps, the `ϰ`-niche and the functional `Q_ϰ`
(Definition 18.3.1); Lemma 18.3.2.

## Main results

* `rho_mem_LII`: `ϱ L(t, q) = L(γ − t, ϱ q)` ((18.1)).
* `mem_classOmega_iff`: **Lemma 18.2.2(a)**: `S ∈ S_ω` iff `ϱ(S − (0, 1/2)) ∈ U_ϰ`, `ϰ = −ω`;
  `isFullOmega_iff`: `S` is full in `S_ω` iff its reduction is full in `U_ϰ`.
* `lem1832`: **Lemma 18.3.2**.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## The reflection `ϱ` -/

/-- The reflection `ϱ(z₁, z₂) = (z₁, −z₂)` (Chapter 18, conventions). -/
def rhoL : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun z := !₂[z 0, -z 1]
  invFun z := !₂[z 0, -z 1]
  map_add' z w := by ext i; fin_cases i <;> simp; ring
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp

@[simp] theorem rhoL_zero (z : ℝ²) : rhoL z 0 = z 0 := by simp [rhoL]

@[simp] theorem rhoL_one (z : ℝ²) : rhoL z 1 = -z 1 := by simp [rhoL]

theorem inner_rhoL_left (z w : ℝ²) : ⟪rhoL z, w⟫ = ⟪z, rhoL w⟫ := by
  rw [inner_eq, inner_eq]; simp

theorem rhoL_e1 (θ t : ℝ) : rhoL (e1 θ t) = e2 (π - θ - t) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rhoL_zero, e1_zero, e2_zero]
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
  · simp only [Fin.mk_one, Fin.isValue, rhoL_one, e1_one, e2_one, neg_neg]
    rw [show π - θ - t = π - (θ + t) by ring, cos_pi_sub, neg_neg]

theorem rhoL_e2 (θ t : ℝ) : rhoL (e2 t) = e1 θ (π - θ - t) := by
  rw [← rhoL.symm_apply_apply (e1 θ (π - θ - t)), rhoL_e1]
  rw [show π - θ - (π - θ - t) = t by ring]
  rfl

/-- `ϱ` reverses time and exchanges the walls: `ϱ z ∈ L(t, ϱ q) ↔ z ∈ L(γ − t, q)` ((18.1)). -/
theorem rho_mem_LII {θ t : ℝ} {q z : ℝ²} :
    rhoL z ∈ LII θ t (rhoL q) ↔ z ∈ LII θ (π - θ - t) q := by
  rw [mem_LII_iff, mem_LII_iff, ← map_sub, inner_rhoL_left, inner_rhoL_left, rhoL_e1, rhoL_e2]
  tauto

theorem rhoL_rhoL (z : ℝ²) : rhoL (rhoL z) = z := by ext i; fin_cases i <;> simp

/-! ## The reduction (Definition 18.2.1, Lemma 18.2.2(a)) -/

/-- The rigid motion `z ↦ ϱ(z − (0, 1/2))` of Lemma 18.2.2(a). -/
def redE : E(2) :=
  (AffineIsometryEquiv.constVAdd ℝ ℝ² (-cH)).trans rhoL.toAffineIsometryEquiv

theorem redE_apply (p : ℝ²) : redE p = rhoL (p - cH) := by
  simp [redE, sub_eq_neg_add]

@[simp] theorem redE_zero (p : ℝ²) : redE p 0 = p 0 := by
  simp [redE_apply, cH]

@[simp] theorem redE_one (p : ℝ²) : redE p 1 = 1 / 2 - p 1 := by
  simp [redE_apply, cH]; ring

theorem redE_mem_Hc (p : ℝ²) : redE p ∈ Hc ↔ p ∈ Hstrip := by
  simp only [Hc, Hstrip, mem_ofPred_eq, redE_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The strip normal `e₁(s)` in the reduced frame is `u_α(−s)` in the frame of `S_ω`. -/
theorem inner_redE_e1 (θ s : ℝ) (p : ℝ²) :
    ⟪redE p, e1 θ s⟫ = ⟪p, u (al θ (-s))⟫ - ⟪cH, u (al θ (-s))⟫ := by
  rw [redE_apply, inner_rhoL_left, rhoL_e1, e2_eq_u_al, inner_sub_left]
  rw [show π - θ - s + θ - π = -s by ring]

/-- The hallway constraint at time `−s` of `S_ω` is the constraint at time `s` of `U_ϰ`. -/
theorem exists_hallAt_iff_redE {θ : ℝ} (hc : 1 + cos θ ≠ 0) (s : ℝ) (S : Set ℝ²) :
    (∃ y, S ⊆ hallAt θ (-s) y) ↔ ∃ q, redE '' S ⊆ LII θ s q := by
  have h := exists_subset_hallAt_iff_LII hc (π - θ - s) S
  rw [show π - θ - s + θ - π = -s by ring] at h
  rw [h]
  simp only [image_subset_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨rhoL q, fun p hp => ?_⟩
    rw [mem_preimage, redE_apply]
    exact rho_mem_LII.2 (hq p hp)
  · rintro ⟨q, hq⟩
    refine ⟨rhoL q, fun p hp => ?_⟩
    have := hq hp
    rw [mem_preimage, redE_apply, ← rhoL_rhoL q] at this
    exact rho_mem_LII.1 this

/-- The family `U_ϰ` (**Definition 18.2.1**): compact sets `S ⊆ H` with `S ⊆ L(t, q)` for some
`q` at every `t ∈ [0, ϰ]`, lying in a strip `{a₀ − 1 ≤ e₁(ϰ) · z ≤ a₀}`. -/
def classU (θ κ : ℝ) : Set (Set ℝ²) :=
  {S | IsCompact S ∧ S ⊆ Hc ∧ (∀ t ∈ Icc 0 κ, ∃ q, S ⊆ LII θ t q) ∧
    ∃ a₀, ∀ z ∈ S, a₀ - 1 ≤ ⟪z, e1 θ κ⟫ ∧ ⟪z, e1 θ κ⟫ ≤ a₀}

/-- A set of `U_ϰ` is *full* (**Definition 18.2.1**) if it meets both lines `z₂ = ±1/2` and its
width in the direction `e₁(ϰ)` is exactly `1`. -/
def IsFullU (θ κ : ℝ) (S : Set ℝ²) : Prop :=
  (∃ z ∈ S, z 1 = 1 / 2) ∧ (∃ z ∈ S, z 1 = -(1 / 2)) ∧
    ∃ a₀, (∀ z ∈ S, a₀ - 1 ≤ ⟪z, e1 θ κ⟫ ∧ ⟪z, e1 θ κ⟫ ≤ a₀) ∧
      (∃ z ∈ S, ⟪z, e1 θ κ⟫ = a₀) ∧ ∃ z ∈ S, ⟪z, e1 θ κ⟫ = a₀ - 1

theorem exists_exitStrip_iff_redE (θ ω : ℝ) (S : Set ℝ²) :
    (∃ h, S ⊆ exitStrip θ ω h) ↔
      ∃ a₀, ∀ z ∈ redE '' S, a₀ - 1 ≤ ⟪z, e1 θ (-ω)⟫ ∧ ⟪z, e1 θ (-ω)⟫ ≤ a₀ := by
  simp only [forall_mem_image, inner_redE_e1, neg_neg, exitStrip, subset_def, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h - ⟪cH, u (al θ ω)⟫, fun p hp => ⟨by linarith [(hh p hp).1], by linarith [(hh p hp).2]⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + ⟪cH, u (al θ ω)⟫, fun p hp => ⟨by linarith [(ha hp).1], by linarith [(ha hp).2]⟩⟩

/-- **Lemma 18.2.2(a)**: for `θ − π < ω < 0` and `ϰ = γ − ε = −ω`, a set `S` belongs to `S_ω`
if and only if `ϱ(S − (0, 1/2)) ∈ U_ϰ`. -/
theorem mem_classOmega_iff {θ ω : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π) (hω : ω < 0) (S : Set ℝ²) :
    S ∈ classOmega θ ω ↔ redE '' S ∈ classU θ (-ω) := by
  have hc := (one_add_cos_pos h0 h1).ne'
  simp only [classOmega, relaxed, classU, mem_ofPred_eq, uIcc_of_ge hω.le]
  rw [← exists_exitStrip_iff_redE, ← redE.toHomeomorph.isCompact_image]
  have hH : S ⊆ Hstrip ↔ redE '' S ⊆ Hc := by
    rw [image_subset_iff]
    exact ⟨fun h p hp => (redE_mem_Hc p).2 (h hp), fun h p hp => (redE_mem_Hc p).1 (h hp)⟩
  have hL : (∀ t ∈ Icc ω 0, ∃ y, S ⊆ hallAt θ t y) ↔
      ∀ t ∈ Icc 0 (-ω), ∃ q, redE '' S ⊆ LII θ t q := by
    constructor
    · intro h t ht
      rw [← exists_hallAt_iff_redE hc]
      exact h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro h t ht
      have := (exists_hallAt_iff_redE hc (-t) S).2 (h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rwa [neg_neg] at this
  rw [hH, hL]
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

/-- **Lemma 18.2.2(a)**, fullness: `S` meets the four sides of its rhombus exactly when
`ϱ(S − (0, 1/2))` is full. -/
theorem isFullOmega_iff (θ ω : ℝ) (S : Set ℝ²) :
    IsFullOmega θ ω S ↔ IsFullU θ (-ω) (redE '' S) := by
  simp only [IsFullOmega, IsFullU, exists_mem_image, forall_mem_image, redE_one, inner_redE_e1,
    neg_neg, exitStrip, subset_def, mem_ofPred_eq]
  refine and_congr ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, by linarith⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, by linarith⟩⟩
    (and_congr ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, by linarith⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, by linarith⟩⟩ ?_)
  set c := ⟪cH, u (al θ ω)⟫
  constructor
  · rintro ⟨h, hh, ⟨p, hp, ep⟩, ⟨p', hp', ep'⟩⟩
    exact ⟨h - c, fun p hp => ⟨by linarith [(hh p hp).1], by linarith [(hh p hp).2]⟩,
      ⟨p, hp, by linarith⟩, ⟨p', hp', by linarith⟩⟩
  · rintro ⟨a, ha, ⟨p, hp, ep⟩, ⟨p', hp', ep'⟩⟩
    exact ⟨a + c, fun p hp => ⟨by linarith [(ha hp).1], by linarith [(ha hp).2]⟩,
      ⟨p, hp, by linarith⟩, ⟨p', hp', by linarith⟩⟩

theorem volume_redE (S : Set ℝ²) : volume (redE '' S) = volume S := volume_image_E2 redE S

/-! ## `ϰ`-caps (Definition 18.3.1) -/

/-- The cap `K_ϰ(S) = H ∩ ⋂_{t ∈ [0, ϰ]} {e₁(t) · z ≤ a(t), e₂(t) · z ≤ b(t)}` cut out by the
outer walls up to time `ϰ` (Definition 18.3.1, Lemma 18.3.2). -/
def capK (θ κ : ℝ) (S : Set ℝ²) : Set ℝ² :=
  Hc ∩ ⋂ t ∈ Icc 0 κ, {z | ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧ ⟪z, e2 t⟫ ≤ dataB S t}

/-- A `ϰ`-cap (**Definition 18.3.1**): a cap of full height (a nonempty closed convex subset of
`H`, bounded on the right, meeting both lines `z₂ = ±1/2`) cut out by its own outer walls for
`0 ≤ t ≤ ϰ`. -/
structure IsCapK (θ κ : ℝ) (K : Set ℝ²) : Prop where
  isClosed : IsClosed K
  convex : Convex ℝ K
  nonempty : K.Nonempty
  subset : K ⊆ Hc
  bddAbove : BddAbove ((fun z : ℝ² => z 0) '' K)
  eq_capK : K = capK θ κ K
  fullHeight : IsFullHeight K

/-- The `ϰ`-niche `N^ϰ(K) = H ∩ (⋃_{0<t<ϰ} W(t, q_K(t)) ∪ {n · z < a₀ − 1})`, with
`n = e₁(ϰ)` and `a₀ = a_K(ϰ)` (**Definition 18.3.1**). -/
def nicheK (K : Set ℝ²) (θ κ : ℝ) : Set ℝ² :=
  Hc ∩ ((⋃ t ∈ Ioo 0 κ, WII θ t (qII K θ t)) ∪ {z | ⟪z, e1 θ κ⟫ < dataA K θ κ - 1})

/-- The area `|K ∖ N^ϰ(K)|` of the surviving set. -/
def areaK (K : Set ℝ²) (θ κ : ℝ) : ℝ≥0∞ := volume (K \ nicheK K θ κ)

/-- The obtuse corner `P⁻ = Π⁻ ∩ {z₂ = −1/2}` of the rhombus, `Π⁻ = {n · z = a₀ − 1}`
(**Definition 18.3.1**). Here `n = e₁(ϰ) = (sin(θ + ϰ), −cos(θ + ϰ)) = (sin ε, cos ε)`. -/
def PminusK (K : Set ℝ²) (θ κ : ℝ) : ℝ² :=
  !₂[(dataA K θ κ - 1 - cos (θ + κ) / 2) / sin (θ + κ), -(1 / 2)]

/-- **The functional** `Q_ϰ(K) = ∫ x_K + ∫_0^ϰ q₁ q₂′ + ½(q₁(ϰ) + P⁻₁)(−½ − q₂(ϰ))`
((18.2), Definition 18.3.1). -/
def QK (K : Set ℝ²) (θ κ : ℝ) : ℝ :=
  (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
    (∫ t in (0 : ℝ)..κ, qII K θ t 0 * deriv (fun t => qII K θ t 1) t) +
    1 / 2 * (qII K θ κ 0 + PminusK K θ κ 0) * (-(1 / 2) - qII K θ κ 1)

variable {θ κ : ℝ}

theorem PminusK_one (K : Set ℝ²) : PminusK K θ κ 1 = -(1 / 2) := by simp [PminusK]

/-- `P⁻` lies on `Π⁻`. -/
theorem inner_PminusK_e1 (K : Set ℝ²) (hs : sin (θ + κ) ≠ 0) :
    ⟪PminusK K θ κ, e1 θ κ⟫ = dataA K θ κ - 1 := by
  rw [inner_eq, e1_zero, e1_one]
  simp only [PminusK]
  simp
  field_simp
  ring

theorem mem_capK_iff {S : Set ℝ²} {z : ℝ²} :
    z ∈ capK θ κ S ↔ z ∈ Hc ∧ ∀ t ∈ Icc 0 κ, ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧
      ⟪z, e2 t⟫ ≤ dataB S t := by
  simp only [capK, mem_inter_iff, mem_iInter₂, mem_ofPred_eq]

theorem subset_capK {S : Set ℝ²} (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 κ, BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) : S ⊆ capK θ κ S := fun _ hz =>
  mem_capK_iff.2 ⟨hH hz, fun t ht => ⟨le_dataA (hb t ht).1 hz, le_dataB (hb t ht).2 hz⟩⟩

theorem capK_subset_halfplanes {S : Set ℝ²} {t : ℝ} (ht : t ∈ Icc 0 κ) {z : ℝ²}
    (hz : z ∈ capK θ κ S) : ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧ ⟪z, e2 t⟫ ≤ dataB S t :=
  (mem_capK_iff.1 hz).2 t ht

theorem dataA_capK {S : Set ℝ²} (hne : S.Nonempty) (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 κ, BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) {t : ℝ} (ht : t ∈ Icc 0 κ) :
    dataA (capK θ κ S) θ t = dataA S θ t := by
  have hsub := subset_capK hH hb
  have hbK : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' capK θ κ S) :=
    ⟨dataA S θ t, by rintro _ ⟨z, hz, rfl⟩; exact (capK_subset_halfplanes ht hz).1⟩
  refine le_antisymm (csSup_le ((hne.mono hsub).image _) ?_) (csSup_le_csSup hbK (hne.image _)
    (image_mono hsub))
  rintro _ ⟨z, hz, rfl⟩
  exact (capK_subset_halfplanes ht hz).1

theorem dataB_capK {S : Set ℝ²} (hne : S.Nonempty) (hH : S ⊆ Hc)
    (hb : ∀ t ∈ Icc 0 κ, BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S)) {t : ℝ} (ht : t ∈ Icc 0 κ) :
    dataB (capK θ κ S) t = dataB S t := by
  have hsub := subset_capK hH hb
  have hbK : BddAbove ((fun z => ⟪z, e2 t⟫) '' capK θ κ S) :=
    ⟨dataB S t, by rintro _ ⟨z, hz, rfl⟩; exact (capK_subset_halfplanes ht hz).2⟩
  refine le_antisymm (csSup_le ((hne.mono hsub).image _) ?_) (csSup_le_csSup hbK (hne.image _)
    (image_mono hsub))
  rintro _ ⟨z, hz, rfl⟩
  exact (capK_subset_halfplanes ht hz).2

theorem capK_congr {S S' : Set ℝ²} (hA : ∀ t ∈ Icc 0 κ, dataA S θ t = dataA S' θ t)
    (hB : ∀ t ∈ Icc 0 κ, dataB S t = dataB S' t) : capK θ κ S = capK θ κ S' := by
  unfold capK
  congr 1
  refine iInter₂_congr fun t ht => ?_
  rw [hA t ht, hB t ht]

theorem nicheK_congr (hκ : 0 ≤ κ) {K K' : Set ℝ²}
    (hA : ∀ t ∈ Icc 0 κ, dataA K θ t = dataA K' θ t)
    (hB : ∀ t ∈ Icc 0 κ, dataB K t = dataB K' t) : nicheK K θ κ = nicheK K' θ κ := by
  unfold nicheK
  rw [hA κ ⟨hκ, le_rfl⟩]
  congr 2
  refine iUnion₂_congr fun t ht => ?_
  have ht' : t ∈ Icc 0 κ := Ioo_subset_Icc_self ht
  rw [qII, qII, yII, yII, hA t ht', hB t ht']

/-- The wall `e₁(0)` bounds `K_ϰ(S)` on the right. -/
theorem bddAbove_capK (hθ : 0 < sin θ) (hκ : 0 ≤ κ) (S : Set ℝ²) :
    BddAbove ((fun z : ℝ² => z 0) '' capK θ κ S) := by
  refine ⟨(dataA S θ 0 + 1 / 2 * |cos θ|) / sin θ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (capK_subset_halfplanes ⟨le_rfl, hκ⟩ hz).1
  rw [inner_eq, e1_zero, e1_one, add_zero] at h1
  obtain ⟨hl, hr⟩ := hz.1
  rw [le_div_iff₀ hθ]
  have : |z 1| ≤ 1 / 2 := abs_le.2 ⟨hl, hr⟩
  have h2 : z 1 * cos θ ≤ 1 / 2 * |cos θ| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
  linarith

theorem capK_eq (θ κ : ℝ) (S : Set ℝ²) : capK θ κ S = Hc ∩ ⋂ t ∈ Icc 0 κ,
    hpLe (π / 2 - (π - θ) + t) (dataA S θ t) ∩ hpLe (t - π / 2) (dataB S t) := by
  unfold capK
  congr 1

theorem isClosed_capK (S : Set ℝ²) : IsClosed (capK θ κ S) := by
  rw [capK_eq, Hc_eq]
  exact ((isClosed_hpLe _ _).inter (isClosed_hpLe _ _)).inter
    (isClosed_biInter fun _ _ => (isClosed_hpLe _ _).inter (isClosed_hpLe _ _))

theorem convex_capK (S : Set ℝ²) : Convex ℝ (capK θ κ S) := by
  rw [capK_eq, Hc_eq]
  exact ((convex_hpLe _ _).inter (convex_hpLe _ _)).inter
    (convex_iInter₂ fun _ _ => (convex_hpLe _ _).inter (convex_hpLe _ _))

/-- A `ϰ`-cap is bounded in the directions of its walls. -/
theorem IsCapK.bdd {K : Set ℝ²} (hK : IsCapK θ κ K) {t : ℝ} (ht : t ∈ Icc 0 κ) :
    BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K) ∧ BddAbove ((fun z => ⟪z, e2 t⟫) '' K) := by
  refine ⟨⟨dataA K θ t, ?_⟩, ⟨dataB K t, ?_⟩⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;>
    have := capK_subset_halfplanes ht (hK.eq_capK ▸ hz : z ∈ capK θ κ K)
  exacts [this.1, this.2]

/-! ## Lemma 18.3.2 -/

/-- The data of a full set of `U_ϰ`: `a(ϰ) = a₀`, the top of its strip. -/
theorem dataA_eq_of_isFullU {S : Set ℝ²} {a₀ : ℝ}
    (ha : ∀ z ∈ S, a₀ - 1 ≤ ⟪z, e1 θ κ⟫ ∧ ⟪z, e1 θ κ⟫ ≤ a₀) (hz : ∃ z ∈ S, ⟪z, e1 θ κ⟫ = a₀) :
    dataA S θ κ = a₀ := by
  obtain ⟨z, hzS, ez⟩ := hz
  refine le_antisymm (csSup_le ⟨_, z, hzS, rfl⟩ ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩; exact (ha w hw).2
  · rw [← ez]
    exact le_csSup ⟨a₀, by rintro _ ⟨w, hw, rfl⟩; exact (ha w hw).2⟩ ⟨z, hzS, rfl⟩

/-- **Lemma 18.3.2.** Let `S ∈ U_ϰ` be full. Then `K = K_ϰ(S)` is a `ϰ`-cap with `a_K = a`,
`b_K = b` on `[0, ϰ]`, `S ⊆ K ∖ N^ϰ(K)`, and `S` has a point on each of the four lines
`z₂ = ±1/2`, `Π⁺ = {n · z = a₀}`, `Π⁻ = {n · z = a₀ − 1}`, `a₀ = a_K(ϰ)`. -/
theorem lem1832 (hθ : 0 < sin θ) (hc : 1 + cos θ ≠ 0) (hκ : 0 ≤ κ) {S : Set ℝ²}
    (hU : S ∈ classU θ κ) (hF : IsFullU θ κ S) :
    IsCapK θ κ (capK θ κ S) ∧
      (∀ t ∈ Icc 0 κ, dataA (capK θ κ S) θ t = dataA S θ t ∧ dataB (capK θ κ S) t = dataB S t) ∧
      S ⊆ capK θ κ S \ nicheK (capK θ κ S) θ κ ∧
      (∃ z ∈ S, z 1 = 1 / 2) ∧ (∃ z ∈ S, z 1 = -(1 / 2)) ∧
      (∃ z ∈ S, ⟪z, e1 θ κ⟫ = dataA (capK θ κ S) θ κ) ∧
      (∃ z ∈ S, ⟪z, e1 θ κ⟫ = dataA (capK θ κ S) θ κ - 1) := by
  obtain ⟨-, hH, hL, -⟩ := hU
  obtain ⟨⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩, a₀, ha, hP, hM⟩ := hF
  have hne : S.Nonempty := ⟨z₁, hz₁⟩
  have hb : ∀ t ∈ Icc 0 κ, BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t ht =>
    let ⟨_, hq⟩ := hL t ht; pattern_bdd hq
  have hsub := subset_capK hH hb
  have hdata : ∀ t ∈ Icc 0 κ,
      dataA (capK θ κ S) θ t = dataA S θ t ∧ dataB (capK θ κ S) t = dataB S t :=
    fun t ht => ⟨dataA_capK hne hH hb ht, dataB_capK hne hH hb ht⟩
  have hκmem : κ ∈ Icc 0 κ := ⟨hκ, le_rfl⟩
  have ha₀ : dataA (capK θ κ S) θ κ = a₀ := by
    rw [(hdata κ hκmem).1, dataA_eq_of_isFullU ha hP]
  have hcap : IsCapK θ κ (capK θ κ S) :=
    { isClosed := isClosed_capK S
      convex := convex_capK S
      nonempty := hne.mono hsub
      subset := inter_subset_left
      bddAbove := bddAbove_capK hθ hκ S
      eq_capK := (capK_congr (fun t ht => (hdata t ht).1) (fun t ht => (hdata t ht).2)).symm
      fullHeight := ⟨⟨z₁, hsub hz₁, e₁⟩, ⟨z₂, hsub hz₂, e₂⟩⟩ }
  have hN : nicheK (capK θ κ S) θ κ = nicheK S θ κ :=
    nicheK_congr hκ (fun t ht => (hdata t ht).1) (fun t ht => (hdata t ht).2)
  refine ⟨hcap, hdata, fun z hz => ⟨hsub hz, ?_⟩, ⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩, ?_, ?_⟩
  · rw [hN]
    rintro ⟨-, hz' | hz'⟩
    · obtain ⟨t, ht, hW⟩ := mem_iUnion₂.1 hz'
      obtain ⟨q, hq⟩ := hL t (Ioo_subset_Icc_self ht)
      exact (subset_LII_qII hθ.ne' hc hq hz).2 hW
    · have h1 : ⟪z, e1 θ κ⟫ < dataA S θ κ - 1 := hz'
      rw [dataA_eq_of_isFullU ha hP] at h1
      linarith [(ha z hz).1]
  · rw [ha₀]; exact hP
  · rw [ha₀]; exact hM

/-! ## Horizontal translates -/

theorem mem_translate_iff {K : Set ℝ²} {v z : ℝ²} : z ∈ (· + v) '' K ↔ z - v ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro h; exact ⟨z - v, h, by simp⟩

/-- The horizontal translate of a `ϰ`-cap is the cap of the translated data. -/
theorem capK_translate {K : Set ℝ²} (hK : IsCapK θ κ K) {v : ℝ²} (hv : v 1 = 0) :
    capK θ κ ((· + v) '' K) = (· + v) '' K := by
  have hne := hK.nonempty
  ext z
  rw [mem_capK_iff, mem_translate_iff]
  conv_rhs => rw [hK.eq_capK, mem_capK_iff]
  have hH : z ∈ Hc ↔ z - v ∈ Hc := by simp [Hc, hv]
  rw [hH]
  refine and_congr Iff.rfl (forall₂_congr fun t ht => ?_)
  rw [dataA_translate hne (hK.bdd ht).1, dataB_translate hne (hK.bdd ht).2, inner_sub_left,
    inner_sub_left]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- A horizontal translate of a `ϰ`-cap is a `ϰ`-cap. -/
theorem IsCapK.translate {K : Set ℝ²} (hK : IsCapK θ κ K) {v : ℝ²} (hv : v 1 = 0) :
    IsCapK θ κ ((· + v) '' K) where
  isClosed := (Homeomorph.addRight v).isClosedMap _ hK.isClosed
  convex := by
    have : (· + v) '' K = (fun x => v + x) '' K := image_congr fun x _ => add_comm x v
    rw [this]; exact hK.convex.translate v
  nonempty := hK.nonempty.image _
  subset := by
    rintro _ ⟨w, hw, rfl⟩
    have := hK.subset hw
    simp only [Hc, mem_ofPred_eq, PiLp.add_apply, hv, add_zero] at this ⊢
    exact this
  bddAbove := by
    obtain ⟨M, hM⟩ := hK.bddAbove
    refine ⟨M + v 0, ?_⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have := hM ⟨w, hw, rfl⟩
    simp only [PiLp.add_apply]
    linarith
  eq_capK := (capK_translate hK hv).symm
  fullHeight := by
    obtain ⟨⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩⟩ := hK.fullHeight
    exact ⟨⟨z₁ + v, ⟨z₁, hz₁, rfl⟩, by simp [hv, e₁]⟩, ⟨z₂ + v, ⟨z₂, hz₂, rfl⟩, by simp [hv, e₂]⟩⟩

/-! ## The named steps of Theorem 18.1.1(a) -/

/-- **Theorem 18.3.4** (the area bound): for `0 < ϰ < γ`, a `ϰ`-cap `K` such that `K ∖ N^ϰ(K)`
contains a point of each of the three lines `z₂ = 1/2`, `z₂ = −1/2` and `Π⁻` has
`|K ∖ N^ϰ(K)| ≤ Q_ϰ(K)`. -/
def Thm1834 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ κ : ℝ, 0 < κ → κ < π - θ → ∀ K : Set ℝ², IsCapK θ κ K →
    (∃ z ∈ K \ nicheK K θ κ, z 1 = 1 / 2) → (∃ z ∈ K \ nicheK K θ κ, z 1 = -(1 / 2)) →
    (∃ z ∈ K \ nicheK K θ κ, ⟪z, e1 θ κ⟫ = dataA K θ κ - 1) →
    areaK K θ κ ≤ ENNReal.ofReal (QK K θ κ)

/-- **Theorem 18.5.2** (the maximum of `Q_ϰ`), the inequality: for `0 < ε < γ`, `ϰ = γ − ε`,
every `ϰ`-cap translated horizontally so that `a_K(ϰ) = ½ cos ε` has `Q_ϰ(K) ≤ Q*_II(θ, ε)`. -/
def Thm1852 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ κ : ℝ, 0 < κ → κ < π - θ → ∀ K : Set ℝ², IsCapK θ κ K →
    dataA K θ κ = 1 / 2 * cos (π - θ - κ) → QK K θ κ ≤ QstarII θ (π - θ - κ)

/-- `Q_ϰ` is invariant under horizontal translation (the remark after Definition 18.3.1: the
extended corner path starts on the upper line and ends on the lower one). -/
def QKTranslate : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ κ : ℝ, 0 < κ → κ < π - θ → ∀ K : Set ℝ², IsCapK θ κ K →
    ∀ x₀ : ℝ, QK ((· + !₂[x₀, 0]) '' K) θ κ = QK K θ κ

/-- **Theorem 18.5.2**, last statement, and **Theorem 18.3.4**, last statement: every full
`S ∈ U_ϰ` has `|S| ≤ Q*_II(θ, ε)`, `ε = γ − ϰ`. -/
theorem volume_le_of_isFullU (h1834 : Thm1834) (h1852 : Thm1852) (hTr : QKTranslate)
    (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ) {S : Set ℝ²}
    (hU : S ∈ classU θ κ) (hF : IsFullU θ κ S) :
    volume S ≤ ENNReal.ofReal (QstarII θ (π - θ - κ)) := by
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc := (one_add_cos_pos (by linarith [pi_pos]) h1).ne'
  obtain ⟨hcap, -, hsub, ⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩, -, ⟨z₃, hz₃, e₃⟩⟩ :=
    lem1832 hsθ hc hκ0.le hU hF
  set K := capK θ κ S
  have harea : volume S ≤ ENNReal.ofReal (QK K θ κ) :=
    (measure_mono hsub).trans (h1834 θ h0 h1 κ hκ0 hκ1 K hcap ⟨z₁, hsub hz₁, e₁⟩
      ⟨z₂, hsub hz₂, e₂⟩ ⟨z₃, hsub hz₃, e₃⟩)
  refine harea.trans (ENNReal.ofReal_le_ofReal ?_)
  -- normalize `a_K(ϰ) = ½ cos ε` by a horizontal translation
  have hs : 0 < sin (θ + κ) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  set x₀ := (1 / 2 * cos (π - θ - κ) - dataA K θ κ) / sin (θ + κ)
  have hv : (!₂[x₀, 0] : ℝ²) 1 = 0 := by simp
  have hK' := hcap.translate hv
  have hA : dataA ((· + !₂[x₀, 0]) '' K) θ κ = 1 / 2 * cos (π - θ - κ) := by
    rw [dataA_translate hcap.nonempty (hcap.bdd ⟨hκ0.le, le_rfl⟩).1, inner_eq, e1_zero, e1_one]
    simp only [x₀]
    simp
    field_simp
    ring
  rw [← hTr θ h0 h1 κ hκ0 hκ1 K hcap x₀]
  exact h1852 θ h0 h1 κ hκ0 hκ1 _ hK' hA

/-- **Theorem 18.1.1(a)** from Theorem 18.3.4, Theorem 18.5.2 and the translation invariance of
`Q_ϰ`, through Lemma 18.2.2(a) and Lemma 18.3.2. -/
theorem thm1811a_of (h1834 : Thm1834) (h1852 : Thm1852) (hTr : QKTranslate) : Thm1811a := by
  intro θ h0 h1 ω hω1 hω2 S hS hF
  have hU := (mem_classOmega_iff (by linarith [pi_pos]) h1 hω2 S).1 hS
  have hFU := (isFullOmega_iff θ ω S).1 hF
  have := volume_le_of_isFullU h1834 h1852 hTr h0 h1 (by linarith) (by linarith) hU hFU
  rwa [volume_redE, show π - θ - -ω = ω - θ + π by ring] at this

end AngledSofa.Obtuse
