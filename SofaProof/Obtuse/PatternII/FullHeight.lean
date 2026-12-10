import SofaProof.Obtuse.PatternII.Caps
import SofaProof.Monotonicity.Teardrop

/-!
# Pattern II: sets of full height (Theorem 17.8.2) from the named steps

`thm1782_of` proves Theorem 17.8.2 (`Thm1782`) from four named steps of Chapter 17:

* `Thm1742`: Theorem 17.4.2 for `ξ = 0`, `A(K) ≤ Q_II(K)` under (C) (needs Lemma 17.4.1,
  the pairing of crossings, and the Banach indicatrix);
* `Lem1732b`: Lemma 17.3.2(b) for `ξ = 0`, (C) from the two extreme heights;
* `Thm1781`: Theorem 17.8.1, `Q_II(K) ≤ T(θ)` with equality only for horizontal translates of
  the teardrop cap;
* `Prop1761d`: Proposition 17.6.1(d), `K_T ∖ N(K_T) = T_θ`.

Proved here: Lemma 2.3.5 (`subset_of_volume_sdiff_eq_zero`, `eq_of_subset_of_volume_eq`) and
the regularity of the teardrop (`closure_interior_teardrop`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## Lemma 2.3.5 -/

/-- **Lemma 2.3.5** (recovery from full area): if `Z` is regularly closed, `X` is closed and
`|Z ∖ X| = 0`, then `Z ⊆ X`. -/
theorem subset_of_volume_sdiff_eq_zero {Z X : Set ℝ²} (hZ : closure (interior Z) = Z)
    (hX : IsClosed X) (h : volume (Z \ X) = 0) : Z ⊆ X := by
  have hU : IsOpen (interior Z \ X) := isOpen_interior.sdiff hX
  have h0 : volume (interior Z \ X) = 0 :=
    measure_mono_null (show interior Z \ X ⊆ Z \ X from fun z hz => ⟨interior_subset hz.1, hz.2⟩) h
  have he : interior Z \ X = ∅ := (hU.measure_eq_zero_iff volume).1 h0
  have hsub : interior Z ⊆ X := fun z hz => by
    by_contra hx
    have : z ∈ interior Z \ X := ⟨hz, hx⟩
    rw [he] at this
    exact this
  rw [← hZ]
  exact closure_minimal hsub hX

/-- **Lemma 2.3.5**, second form: a closed subset of a regularly closed set `Z` of the same
finite area equals `Z`. -/
theorem eq_of_subset_of_volume_eq {Z X : Set ℝ²} (hZ : closure (interior Z) = Z)
    (hX : IsClosed X) (hXZ : X ⊆ Z) (hfin : volume Z ≠ ∞) (hv : volume X = volume Z) :
    X = Z := by
  refine hXZ.antisymm (subset_of_volume_sdiff_eq_zero hZ hX ?_)
  rw [measure_sdiff hXZ hX.nullMeasurableSet (hv ▸ hfin), hv, tsub_self]

/-- The teardrop is regularly closed: it is a convex body of positive area. -/
theorem closure_interior_teardrop {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    closure (interior (teardrop θ)) = teardrop θ := by
  have hconv : Convex ℝ (teardrop θ) := convex_convexHull ℝ _
  have hcl : IsClosed (teardrop θ) := (Teardrop.isCompact_teardrop θ).isClosed
  have hint : (interior (teardrop θ)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hfr : teardrop θ ⊆ frontier (teardrop θ) := by
      rw [frontier, hne, sdiff_empty, hcl.closure_eq]
    have h0' := measure_mono_null hfr (hconv.addHaar_frontier volume)
    rw [Teardrop.obtuseBounds_tearArea' θ h0 h1, ENNReal.ofReal_eq_zero] at h0'
    linarith [Monotonicity.Tarea_pos h0 h1]
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hcl.closure_eq]

/-! ## The named steps -/

/-- **Theorem 17.4.2** for `ξ = 0` (tracks U2a, U2x): every cap of full height that satisfies
(C) has `A(K) ≤ Q_II(K)`. -/
def Thm1742 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K → CondC K θ →
    areaII K θ ≤ ENNReal.ofReal (QII K θ)

/-- **Lemma 17.3.2(b)** for `ξ = 0` (track U2a): if `K ∖ N(K)` contains a point of each line
`z₂ = ±1/2`, then `K` satisfies (C). -/
def Lem1732b : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K →
    (∃ z ∈ K \ nicheII K θ, z 1 = 1 / 2) → (∃ z ∈ K \ nicheII K θ, z 1 = -(1 / 2)) → CondC K θ

/-- **Theorem 17.8.1** (track U2b): for every cap `K` of full height, `Q_II(K) ≤ T(θ)`, with
equality only if `K` is a horizontal translate of the teardrop cap `K_T`. (The printed
statement gives the identity `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T})`; this is its consequence.) -/
def Thm1781 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K →
    QII K θ ≤ Tarea θ ∧ (QII K θ = Tarea θ → ∃ x₀ : ℝ, K = (· + !₂[x₀, 0]) '' capT θ)

/-- **Proposition 17.6.1(d)** (track U2b): `K_T ∖ N(K_T) = T_θ`. -/
def Prop1761d : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → capT θ \ nicheII (capT θ) θ = teardrop θ

/-- **Theorem 17.8.2** (optimality of the teardrop among sets of full height). For
`π/2 < θ < π`, every `S ∈ S_II` meeting both lines of the strip `P` has `|S| ≤ T(θ)`, with
equality only if `S = T_θ + (x₀, 1/2)`. -/
def Thm1782 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ S ∈ classII θ, (∃ p ∈ S, p 1 = 0) → (∃ p ∈ S, p 1 = 1) →
    volume S ≤ ENNReal.ofReal (Tarea θ) ∧
      (volume S = ENNReal.ofReal (Tarea θ) → ∃ x₀ : ℝ, S = (· + !₂[x₀, 1 / 2]) '' teardrop θ)

/-! ## Proof of Theorem 17.8.2 -/

/-- The data of a pattern-II set in `H` are bounded (Definition 17.1.2). -/
theorem bdd_of_LII {θ : ℝ} {S : Set ℝ²} (hL : ∀ t ∈ Icc 0 (π - θ), ∃ q, S ⊆ LII θ t q) :
    ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t ht =>
  let ⟨_, hq⟩ := hL t ht; pattern_bdd hq

/-- The teardrop cap is a cap, and its data are bounded. -/
theorem isCapII_capT {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) : IsCapII θ (capT θ) := by
  have h : Teardrop.Angle θ := ⟨h0, h1⟩
  have hL : ∀ t ∈ Icc 0 (π - θ), ∃ q, teardrop θ ⊆ LII θ t q := fun t ht =>
    ⟨_, fun z hz => (teardrop_subset_LII h ht hz).2⟩
  exact isCapII_capII h.sin_pos h.gamma_pos.le ⟨0, Teardrop.zero_mem_teardrop h.gamma_pos.le⟩
    (fun z hz => (teardrop_subset_LII h ⟨le_rfl, h.gamma_pos.le⟩ hz).1) (bdd_of_LII hL)

/-- **Theorem 17.8.2** from Theorems 17.4.2 (`ξ = 0`), 17.8.1, Lemma 17.3.2(b) and
Proposition 17.6.1(d). -/
theorem thm1782_of (h1742 : Thm1742) (h1732 : Lem1732b) (h1781 : Thm1781)
    (h1761 : Prop1761d) : Thm1782 := by
  intro θ h0 h1 S hS ⟨p₀, hp₀, e₀⟩ ⟨p₁, hp₁, e₁⟩
  have hA : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := hA.sin_pos
  have hγ := hA.gamma_pos
  have hc := (one_add_cos_pos (by linarith [pi_pos]) h1).ne'
  obtain ⟨hK, hH, hL⟩ := (mem_classII_iff (by linarith [pi_pos]) h1).1 hS
  -- move into the centered strip
  set S₀ := (· + -cH) '' S with hS₀
  have hmem : ∀ p, p ∈ S → p - cH ∈ S₀ := fun p hp => ⟨p, hp, (sub_eq_add_neg p cH).symm⟩
  have hmem' : ∀ z ∈ S₀, ∃ p ∈ S, z = p - cH := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, (sub_eq_add_neg p cH).symm⟩
  have hne : S₀.Nonempty := ⟨_, hmem p₀ hp₀⟩
  have hH₀ : S₀ ⊆ Hc := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := hmem' z hz; exact hH p hp
  have hL₀ : ∀ t ∈ Icc 0 (π - θ), ∃ q, S₀ ⊆ LII θ t q := fun t ht => by
    obtain ⟨q, hq⟩ := hL t ht
    exact ⟨q, fun z hz => by obtain ⟨p, hp, rfl⟩ := hmem' z hz; exact hq p hp⟩
  have hb := bdd_of_LII hL₀
  set K := capII θ S₀ with hKdef
  have hKcap : IsCapII θ K := isCapII_capII hs hγ.le hne hH₀ hb
  have hy₁ : (p₁ - cH) 1 = 1 / 2 := by simp [cH, e₁]; norm_num
  have hy₀ : (p₀ - cH) 1 = -(1 / 2) := by simp [cH, e₀]
  have hFH : IsFullHeight K := isFullHeight_capII hH₀ hb ⟨_, hmem p₁ hp₁, hy₁⟩ ⟨_, hmem p₀ hp₀, hy₀⟩
  have hsub : S₀ ⊆ K \ nicheII K θ := subset_capII_sdiff_nicheII hs hc hne hH₀ hL₀
  have hC : CondC K θ := h1732 θ h0 h1 K hKcap hFH ⟨_, hsub (hmem p₁ hp₁), hy₁⟩
    ⟨_, hsub (hmem p₀ hp₀), hy₀⟩
  have hvol : volume S = volume S₀ := (volume_translate S (-cH)).symm
  have hAQ := h1742 θ h0 h1 K hKcap hFH hC
  obtain ⟨hQ, hQeq⟩ := h1781 θ h0 h1 K hKcap hFH
  have hle : volume S ≤ ENNReal.ofReal (QII K θ) :=
    hvol ▸ (measure_mono hsub).trans hAQ
  refine ⟨hle.trans (ENNReal.ofReal_le_ofReal hQ), fun heq => ?_⟩
  -- equality forces `K = K_T + (x₀, 0)`
  have hT := Monotonicity.Tarea_pos h0.le h1
  have hTQ : Tarea θ ≤ QII K θ := by
    rw [heq] at hle
    rcases (ENNReal.ofReal_le_ofReal_iff').1 hle with h | h
    · exact h
    · linarith
  obtain ⟨x₀, hx₀⟩ := hQeq (le_antisymm hQ hTQ)
  set v : ℝ² := !₂[x₀, 0]
  have hv : v 1 = 0 := by simp [v]
  have hTcap := isCapII_capT h0.le h1
  have hN : nicheII K θ = (· + v) '' nicheII (capT θ) θ := by
    rw [hx₀]
    exact nicheII_translate hs.ne' hTcap.nonempty (fun t ht => hTcap.bdd ht) hv
  have hsurv : K \ nicheII K θ = (· + v) '' teardrop θ := by
    rw [hN, ← h1761 θ h0 h1, image_sdiff (add_left_injective v), ← hx₀]
  rw [hsurv] at hsub
  -- recover `S₀ = T_θ + (x₀, 0)` from the full area
  set X := (· + -v) '' S₀ with hX
  have hXT : X ⊆ teardrop θ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsub hz
    simpa using hw
  have hXc : IsClosed X :=
    ((hK.image (by fun_prop)).image (by fun_prop) : IsCompact X).isClosed
  have hXv : volume X = volume (teardrop θ) := by
    rw [hX, volume_translate, ← hvol, heq, Teardrop.obtuseBounds_tearArea' θ h0.le h1]
  have hXeq := eq_of_subset_of_volume_eq (closure_interior_teardrop h0.le h1) hXc hXT
    (by rw [Teardrop.obtuseBounds_tearArea' θ h0.le h1]; exact ENNReal.ofReal_ne_top) hXv
  refine ⟨x₀, ?_⟩
  have hSX : S = (· + (v + cH)) '' X := by
    rw [hX, hS₀, image_image, image_image]
    conv_lhs => rw [← image_id S]
    congr 1
    funext p
    simp only [id]
    abel
  rw [hSX, hXeq]
  congr 1
  funext z
  congr 1
  ext i; fin_cases i <;> simp [v, cH]

end AngledSofa.Obtuse
