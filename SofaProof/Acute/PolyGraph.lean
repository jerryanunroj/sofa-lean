import SofaProof.Acute.PolyCap

/-!
# Polygon caps and niches as regions between graphs (Section 6.2, Lemma 6.5.3)

This is the port of sofa-formal's `Sofa.PolyGraph` to the angled hallway, with the angle changes
of §2.1 of the plan: the wedge of `t ∈ Θ` has normals `α(t) = t + π/2 − θ` and `β(t) = t + π/2`
(instead of `t` and `t + π/2`), and the fan normals are `α(ω)` and `π/2` (instead of `ω` and
`π/2`). For `0 < ω ≤ θ ≤ π/2` all normals of `Θ⋄` lie in `(0, π)`, so every defining line is a
graph over the `x`-axis.

For `h : ℝ → ℝ` (prescribed support values on `Θ⋄`) we define
* the cap roof `U_h = min_{s ∈ Θ⋄} ℓ_{s,h(s)}`, the fan floor `f_h = max_{s ∈ Φ} ℓ_{s,h(s)-1}`,
  and the niche roof `R_h = max_{t ∈ Θ} min(ℓ_{α(t),h(α(t))-1}, ℓ_{β(t),h(β(t))-1})`;
* `C_Θ(h) = {f_h ≤ y ≤ U_h}` (`capHθ`), `N_Θ(h) = {f_h ≤ y < R_h}` (`nicheHθ`) and
  `A_Θ(h) = ∫ ((U_h − f_h)⁺ − (R_h − f_h)⁺)` (`areaHθ`), the objects `C_Θ(h)`, `N_Θ(h)`,
  `A_Θ(h)` of Section 6.5;
* the graph forms `sigmaHθ`, `tauHθ` of `σ_K({φ})` and `τ_K(φ)`.

## Main statements

* `polyAreaθ_eq_areaHθ`: `A_Θ(K) = A_Θ(h_K)` for an ω-cap `K` (Section 6.5).
* `hasDerivAt_areaH_pushθ`: the first variation of Lemma 6.5.3,
  `d/dη A_Θ(h + η 1_φ) = σ(φ) − τ(φ)` at `η = 0`.
* `sum_sigmaH_sub_tauHθ`, `exists_tauH_lt_sigmaHθ`: Lemma 6.5.1 in graph form.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

/-- Standing hypotheses of Chapter 6: a setup `0 < ω ≤ θ ≤ π/2` and an angle set `Θ ⊆ (0, ω)`. -/
structure PolySetupθ (θ ω : ℝ) (Θ : Finset ℝ) : Prop where
  setup : Setup θ ω
  angles : IsAngleSet ω Θ

/-- The fixed normals `Φ = {α(ω), π/2}` as a finset. -/
def fanθFin (θ ω : ℝ) : Finset ℝ := {al θ ω, π / 2}

variable {θ ω : ℝ} {Θ : Finset ℝ}

lemma mem_fanθFin {s : ℝ} : s ∈ fanθFin θ ω ↔ s = al θ ω ∨ s = π / 2 := by simp [fanθFin]

lemma al_mem_fanθFin (θ ω : ℝ) : al θ ω ∈ fanθFin θ ω := mem_fanθFin.2 (Or.inl rfl)

lemma pi_div_two_mem_fanθFin (θ ω : ℝ) : π / 2 ∈ fanθFin θ ω := mem_fanθFin.2 (Or.inr rfl)

lemma fanθFin_nonempty (θ ω : ℝ) : (fanθFin θ ω).Nonempty := ⟨_, al_mem_fanθFin θ ω⟩

lemma fanθFin_subset (θ ω : ℝ) (Θ : Finset ℝ) : fanθFin θ ω ⊆ diamondθFin θ ω Θ :=
  Finset.subset_union_right

lemma diamondθFin_nonempty (θ ω : ℝ) (Θ : Finset ℝ) : (diamondθFin θ ω Θ).Nonempty :=
  (fanθFin_nonempty θ ω).mono (fanθFin_subset θ ω Θ)

lemma mem_diamondθFin_iff {s : ℝ} :
    s ∈ diamondθFin θ ω Θ ↔ (∃ t ∈ Θ, al θ t = s) ∨ (∃ t ∈ Θ, be t = s) ∨ s ∈ fanθFin θ ω := by
  simp only [diamondθFin, fanθFin, Finset.mem_union, Finset.mem_image, or_assoc]

lemma al_mem_diamondθFin {t : ℝ} (ht : t ∈ Θ) : al θ t ∈ diamondθFin θ ω Θ :=
  mem_diamondθFin_iff.2 (Or.inl ⟨t, ht, rfl⟩)

lemma be_mem_diamondθFin {t : ℝ} (ht : t ∈ Θ) : be t ∈ diamondθFin θ ω Θ :=
  mem_diamondθFin_iff.2 (Or.inr (Or.inl ⟨t, ht, rfl⟩))

lemma mem_diamondθFin_of_fan {s : ℝ} (hs : s ∈ fanθFin θ ω) : s ∈ diamondθFin θ ω Θ :=
  fanθFin_subset θ ω Θ hs

theorem sin_al_eq (θ t : ℝ) : sin (al θ t) = cos (θ - t) := by
  rw [show al θ t = π / 2 - (θ - t) by simp only [al]; ring, sin_pi_div_two_sub]

theorem cos_al_eq (θ t : ℝ) : cos (al θ t) = sin (θ - t) := by
  rw [show al θ t = π / 2 - (θ - t) by simp only [al]; ring, cos_pi_div_two_sub]

theorem sin_be_eq (t : ℝ) : sin (be t) = cos t := by rw [be, sin_add_pi_div_two]

theorem cos_be_eq (t : ℝ) : cos (be t) = -sin t := by rw [be, cos_add_pi_div_two]

namespace PolySetupθ

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma nonempty : Θ.Nonempty := hP.angles.1

lemma mem_Θ {t : ℝ} (ht : t ∈ Θ) : 0 < t ∧ t < ω := hP.angles.2 t ht

lemma sin_al_pos {t : ℝ} (ht : t ∈ Θ) : 0 < sin (al θ t) := by
  have := hP.mem_Θ ht
  rw [sin_al_eq]
  exact cos_pos_of_mem_Ioo ⟨by linarith [hP.setup.ω_le, pi_pos],
    by linarith [hP.setup.θ_le]⟩

lemma cos_al_pos {t : ℝ} (ht : t ∈ Θ) : 0 < cos (al θ t) := by
  have := hP.mem_Θ ht
  rw [cos_al_eq]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hP.setup.ω_le])
    (by linarith [hP.setup.θ_le, pi_pos])

lemma sin_be_pos {t : ℝ} (ht : t ∈ Θ) : 0 < sin (be t) := by
  have := hP.mem_Θ ht
  rw [sin_be_eq]
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hP.setup.ω_le_pi_div_two]⟩

lemma cos_be_neg {t : ℝ} (ht : t ∈ Θ) : cos (be t) < 0 := by
  have := hP.mem_Θ ht
  rw [cos_be_eq, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi this.1 (by linarith [hP.setup.ω_le_pi_div_two, pi_pos])

lemma bounds {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) : 0 < s ∧ s < π := by
  have h0 := hP.setup.ω_pos
  have h1 := hP.setup.ω_le
  have h2 := hP.setup.θ_le
  rcases mem_diamondθFin_iff.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hs
  · have := hP.mem_Θ ht
    simp only [al]
    exact ⟨by linarith, by linarith [pi_pos]⟩
  · have := hP.mem_Θ ht
    simp only [be]
    exact ⟨by linarith [pi_pos], by linarith⟩
  · rcases mem_fanθFin.1 hs with rfl | rfl
    · simp only [al]
      exact ⟨by linarith, by linarith [pi_pos]⟩
    · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma sin_pos {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) : 0 < sin s :=
  Real.sin_pos_of_pos_of_lt_pi (hP.bounds hs).1 (hP.bounds hs).2

lemma sin_pos_fan {s : ℝ} (hs : s ∈ fanθFin θ ω) : 0 < sin s :=
  hP.sin_pos (mem_diamondθFin_of_fan hs)

lemma cot_injOn : Set.InjOn (fun s => cos s / sin s) (diamondθFin θ ω Θ : Set ℝ) := by
  intro s hs s' hs' hss'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (cot_lt_cot (hP.bounds hs).1 hlt (hP.bounds hs').2).ne' hss'
  · exact (cot_lt_cot (hP.bounds hs').1 hlt (hP.bounds hs).2).ne hss'

lemma al_ne_fan {t : ℝ} (ht : t ∈ Θ) {s : ℝ} (hs : s ∈ fanθFin θ ω) : al θ t ≠ s := by
  have := hP.mem_Θ ht
  have h2 := hP.setup.ω_le
  rcases mem_fanθFin.1 hs with rfl | rfl
  · simp only [al]; intro h; linarith
  · simp only [al]; intro h; linarith

lemma be_ne_fan {t : ℝ} (ht : t ∈ Θ) {s : ℝ} (hs : s ∈ fanθFin θ ω) : be t ≠ s := by
  have := hP.mem_Θ ht
  have h2 := hP.setup.ω_le
  rcases mem_fanθFin.1 hs with rfl | rfl
  · simp only [al, be]; intro h; linarith
  · simp only [be]; intro h; linarith

lemma be_ne_al {t t' : ℝ} (ht : t ∈ Θ) (ht' : t' ∈ Θ) : be t ≠ al θ t' := by
  have := hP.mem_Θ ht
  have := hP.mem_Θ ht'
  have h2 := hP.setup.ω_le
  simp only [al, be]; intro h; linarith

end PolySetupθ

/-! ## The three graphs -/

variable (θ ω Θ)

/-- The cap roof `U_h = min_{s ∈ Θ⋄} ℓ_{s, h(s)}`. -/
def roofUθ (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (diamondθFin θ ω Θ).inf' (diamondθFin_nonempty θ ω Θ) fun s => lineFn s (h s) x

/-- The fan floor `f_h = max_{s ∈ Φ} ℓ_{s, h(s) - 1}`. -/
def floorFθ (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (fanθFin θ ω).sup' (fanθFin_nonempty θ ω) fun s => lineFn s (h s - 1) x

/-- The niche roof `R_h = max_{t ∈ Θ} min(ℓ_{α(t), h(α(t))-1}, ℓ_{β(t), h(β(t))-1})`. -/
def roofRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Θ.sup' hΘ fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)

/-- The polygon cap `C_Θ(h)`. -/
def capHθ (h : ℝ → ℝ) : Set ℝ² := {p | floorFθ θ ω h (p 0) ≤ p 1 ∧ p 1 ≤ roofUθ θ ω Θ h (p 0)}

/-- The polygon niche `N_Θ(h)`. -/
def nicheHθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : Set ℝ² :=
  {p | floorFθ θ ω h (p 0) ≤ p 1 ∧ p 1 < roofRθ θ Θ hΘ h (p 0)}

/-- The integrand of `A_Θ(h)`. -/
def areaIntegrandθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 - max (roofRθ θ Θ hΘ h x - floorFθ θ ω h x) 0

/-- The polygon area functional `A_Θ(h)` (Section 6.5). -/
def areaHθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : ℝ := ∫ x, areaIntegrandθ θ ω Θ hΘ h x

variable {θ ω Θ}

lemma continuous_roofUθ (h : ℝ → ℝ) : Continuous (roofUθ θ ω Θ h) :=
  Continuous.finset_inf'_apply (diamondθFin_nonempty θ ω Θ) fun s _ => continuous_lineFn s (h s)

lemma continuous_floorFθ (h : ℝ → ℝ) : Continuous (floorFθ θ ω h) :=
  Continuous.finset_sup'_apply (fanθFin_nonempty θ ω) fun s _ => continuous_lineFn s (h s - 1)

lemma continuous_roofRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : Continuous (roofRθ θ Θ hΘ h) :=
  Continuous.finset_sup'_apply hΘ fun t _ =>
    (continuous_lineFn (al θ t) (h (al θ t) - 1)).min (continuous_lineFn (be t) (h (be t) - 1))

lemma continuous_areaIntegrandθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) :
    Continuous (areaIntegrandθ θ ω Θ hΘ h) := by
  have h1 := continuous_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h
  have h2 := continuous_floorFθ (θ := θ) (ω := ω) h
  have h3 := continuous_roofRθ (θ := θ) hΘ h
  unfold areaIntegrandθ
  fun_prop

/-! ## Half-plane descriptions -/

section HalfPlane

variable (hP : PolySetupθ θ ω Θ)
include hP
lemma floorF_le_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    floorFθ θ ω h (p 0) ≤ p 1 ↔ ∀ s ∈ fanθFin θ ω, h s - 1 ≤ ⟪p, u s⟫ := by
  rw [floorFθ, Finset.sup'_le_iff]
  exact forall₂_congr fun s hs => lineFn_le_iff (hP.sin_pos_fan hs) _ _

lemma floorF_lt_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    floorFθ θ ω h (p 0) < p 1 ↔ ∀ s ∈ fanθFin θ ω, h s - 1 < ⟪p, u s⟫ := by
  rw [floorFθ, Finset.sup'_lt_iff]
  exact forall₂_congr fun s hs => lineFn_lt_iff (hP.sin_pos_fan hs) _ _

lemma le_roofU_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    p 1 ≤ roofUθ θ ω Θ h (p 0) ↔ ∀ s ∈ diamondθFin θ ω Θ, ⟪p, u s⟫ ≤ h s := by
  rw [roofUθ, Finset.le_inf'_iff]
  exact forall₂_congr fun s hs => le_lineFn_iff (hP.sin_pos hs) _ _

lemma lt_roofR_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    p 1 < roofRθ θ Θ hP.nonempty h (p 0) ↔
      ∃ t ∈ Θ, ⟪p, u (al θ t)⟫ < h (al θ t) - 1 ∧ ⟪p, u (be t)⟫ < h (be t) - 1 := by
  rw [roofRθ, Finset.lt_sup'_iff]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [lt_min_iff, lt_lineFn_iff (hP.sin_pos (al_mem_diamondθFin ht)),
    lt_lineFn_iff (hP.sin_pos (be_mem_diamondθFin ht))]

lemma mem_capH_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    p ∈ capHθ θ ω Θ h ↔
      (∀ s ∈ fanθFin θ ω, h s - 1 ≤ ⟪p, u s⟫) ∧ ∀ s ∈ diamondθFin θ ω Θ, ⟪p, u s⟫ ≤ h s :=
  and_congr (floorF_le_iffθ hP) (le_roofU_iffθ hP)

lemma mem_nicheH_iffθ {h : ℝ → ℝ} {p : ℝ²} :
    p ∈ nicheHθ θ ω Θ hP.nonempty h ↔
      (∀ s ∈ fanθFin θ ω, h s - 1 ≤ ⟪p, u s⟫) ∧
        ∃ t ∈ Θ, ⟪p, u (al θ t)⟫ < h (al θ t) - 1 ∧ ⟪p, u (be t)⟫ < h (be t) - 1 :=
  and_congr (floorF_le_iffθ hP) (lt_roofR_iffθ hP)

omit hP in
lemma forall_fanFinθ {P : ℝ → Prop} : (∀ s ∈ fanθFin θ ω, P s) ↔ P (al θ ω) ∧ P (π / 2) := by
  simp [fanθFin]

omit hP in
lemma forall_diamondFinθ {P : ℝ → Prop} :
    (∀ s ∈ diamondθFin θ ω Θ, P s) ↔
      (∀ t ∈ Θ, P (al θ t)) ∧ (∀ t ∈ Θ, P (be t)) ∧ P (al θ ω) ∧ P (π / 2) := by
  simp only [mem_diamondθFin_iff, mem_fanθFin]
  constructor
  · intro H
    exact ⟨fun t ht => H _ (Or.inl ⟨t, ht, rfl⟩), fun t ht => H _ (Or.inr (Or.inl ⟨t, ht, rfl⟩)),
      H _ (Or.inr (Or.inr (Or.inl rfl))), H _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨H1, H2, H3, H4⟩ s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
    exacts [H1 t ht, H2 t ht, H3, H4]

end HalfPlane

/-! ## Identification with the definitions of Section 6.2 for caps -/

section Caps

variable {K : Set ℝ²} (hP : PolySetupθ θ ω Θ)
include hP

omit hP in
lemma fan_eqθ {h : ℝ → ℝ} (h1 : h (al θ ω) = 1) (h2 : h (π / 2) = 1) :
    fanθ θ ω = {p | ∀ s ∈ fanθFin θ ω, h s - 1 ≤ ⟪p, u s⟫} := by
  ext p
  rw [mem_ofPred_eq, forall_fanFinθ, h1, h2, sub_self, inner_u_pi_div_two]
  exact ⟨fun hp => ⟨hp.2, hp.1⟩, fun hp => ⟨hp.2, hp.1⟩⟩

lemma polyCapθ_eq_capHθ (hK : IsCapθ θ ω K) :
    polyCapθ θ ω Θ K = capHθ θ ω Θ (supportFn K) := by
  ext p
  rw [mem_capH_iffθ hP, forall_fanFinθ, forall_diamondFinθ, hK.supp_end, hK.supp_top, sub_self,
    inner_u_pi_div_two]
  simp only [polyCapθ, Pθ, Hstrip, mem_inter_iff, mem_iInter₂, QplusSθ, hpLe, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨⟨h3, h1⟩, fun t ht => (h5 t ht).1, fun t ht => (h5 t ht).2, h4, h2⟩
  · rintro ⟨⟨h3, h1⟩, h5, h6, h4, h2⟩
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, fun t ht => ⟨h5 t ht, h6 t ht⟩⟩

lemma polyNicheθ_eq_nicheHθ (hK : IsCapθ θ ω K) :
    polyNicheθ θ ω Θ K = nicheHθ θ ω Θ hP.nonempty (supportFn K) := by
  have hfan := fan_eqθ hK.supp_end hK.supp_top
  ext p
  rw [mem_nicheH_iffθ hP]
  simp only [polyNicheθ, mem_inter_iff, hfan, mem_iUnion₂, wedgeS, hpLt, mem_ofPred_eq,
    exists_prop]

end Caps

/-! ## A uniform window containing the supports -/

section Bound

lemma lineFn_le_of_cos_pos {s c K₀ x : ℝ} (hs : 0 < sin s) (hc : 0 < cos s)
    (hx : (c - K₀ * sin s) / cos s ≤ x) : lineFn s c x ≤ K₀ := by
  rw [div_le_iff₀ hc] at hx
  rw [lineFn, div_le_iff₀ hs]
  linarith

lemma lineFn_le_of_cos_neg {s c K₀ x : ℝ} (hs : 0 < sin s) (hc : cos s < 0)
    (hx : (c - K₀ * sin s) / (-cos s) ≤ -x) : lineFn s c x ≤ K₀ := by
  rw [div_le_iff₀ (neg_pos.2 hc)] at hx
  rw [lineFn, div_le_iff₀ hs]
  linarith

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- Outside a fixed window `[-M, M]`, all perturbations (by at most `1`) of `h` have
`U ≤ f` and `R ≤ f`. -/
theorem exists_windowθ (h : ℝ → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ h' : ℝ → ℝ, (∀ s ∈ diamondθFin θ ω Θ, |h' s - h s| ≤ 1) →
      ∀ x, M ≤ |x| → roofUθ θ ω Θ h' x ≤ floorFθ θ ω h' x ∧
        roofRθ θ Θ hP.nonempty h' x ≤ floorFθ θ ω h' x := by
  obtain ⟨t₁, ht₁⟩ := hP.nonempty
  set K₀ := h (π / 2) - 2 with hK₀
  set Mp := Θ.sup' hP.nonempty fun t => (h (al θ t) + 1 - K₀ * sin (al θ t)) / cos (al θ t)
    with hMp
  set Mm := Θ.sup' hP.nonempty fun t => (h (be t) + 1 - K₀ * sin (be t)) / (-cos (be t))
    with hMm
  refine ⟨max (max Mp Mm) 1, lt_max_of_lt_right one_pos, fun h' hh' x hx => ?_⟩
  have hbd : ∀ s ∈ diamondθFin θ ω Θ, h' s ≤ h s + 1 := fun s hs => by
    have := (abs_le.1 (hh' s hs)).2; linarith
  have hfl : K₀ ≤ floorFθ θ ω h' x := by
    refine le_trans ?_ (Finset.le_sup' (fun s => lineFn s (h' s - 1) x)
      (pi_div_two_mem_fanθFin θ ω))
    simp only [lineFn, sin_pi_div_two, cos_pi_div_two, mul_zero, sub_zero, div_one]
    have := (abs_le.1 (hh' (π / 2) (mem_diamondθFin_of_fan (pi_div_two_mem_fanθFin θ ω)))).1
    rw [hK₀]
    linarith
  have hkey : ∃ s ∈ diamondθFin θ ω Θ, lineFn s (h' s) x ≤ K₀ ∧ ∀ t ∈ Θ,
      min (lineFn (al θ t) (h' (al θ t) - 1) x) (lineFn (be t) (h' (be t) - 1) x) ≤ K₀ := by
    rcases le_abs'.1 hx with hx | hx
    · -- far left
      have hx' : x ≤ -Mm := by
        have : Mm ≤ max (max Mp Mm) 1 := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      have hM : ∀ t ∈ Θ, (h (be t) + 1 - K₀ * sin (be t)) / (-cos (be t)) ≤ -x := fun t ht =>
        (Finset.le_sup' (fun t => (h (be t) + 1 - K₀ * sin (be t)) / (-cos (be t))) ht).trans
          (by linarith)
      have hMb : ∀ t ∈ Θ, ∀ c ≤ h (be t) + 1, lineFn (be t) c x ≤ K₀ := fun t ht c hc =>
        (lineFn_mono (hP.sin_be_pos ht) hc x).trans
          (lineFn_le_of_cos_neg (hP.sin_be_pos ht) (hP.cos_be_neg ht) (hM t ht))
      exact ⟨be t₁, be_mem_diamondθFin ht₁, hMb t₁ ht₁ _ (hbd _ (be_mem_diamondθFin ht₁)),
        fun t ht => (min_le_right _ _).trans
          (hMb t ht _ (by linarith [hbd _ (be_mem_diamondθFin (ω := ω) ht)]))⟩
    · -- far right
      have hx' : Mp ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
      have hM : ∀ t ∈ Θ, (h (al θ t) + 1 - K₀ * sin (al θ t)) / cos (al θ t) ≤ x :=
        fun t ht => (Finset.le_sup'
          (fun t => (h (al θ t) + 1 - K₀ * sin (al θ t)) / cos (al θ t)) ht).trans hx'
      have hMa : ∀ t ∈ Θ, ∀ c ≤ h (al θ t) + 1, lineFn (al θ t) c x ≤ K₀ := fun t ht c hc =>
        (lineFn_mono (hP.sin_al_pos ht) hc x).trans
          (lineFn_le_of_cos_pos (hP.sin_al_pos ht) (hP.cos_al_pos ht) (hM t ht))
      exact ⟨al θ t₁, al_mem_diamondθFin ht₁, hMa t₁ ht₁ _ (hbd _ (al_mem_diamondθFin ht₁)),
        fun t ht => (min_le_left _ _).trans
          (hMa t ht _ (by linarith [hbd _ (al_mem_diamondθFin (ω := ω) ht)]))⟩
  obtain ⟨s, hs, hsK, hR⟩ := hkey
  refine ⟨((Finset.inf'_le _ hs).trans hsK).trans hfl, ?_⟩
  exact ((Finset.sup'_le_iff _ _).2 hR).trans hfl

lemma areaIntegrand_eq_zeroθ {h : ℝ → ℝ} {x : ℝ} (hU : roofUθ θ ω Θ h x ≤ floorFθ θ ω h x)
    (hR : roofRθ θ Θ hP.nonempty h x ≤ floorFθ θ ω h x) : areaIntegrandθ θ ω Θ hP.nonempty h x = 0 := by
  rw [areaIntegrandθ, max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

lemma integrable_posPart_Uθ (h : ℝ → ℝ) :
    Integrable fun x => max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  refine Continuous.integrable_of_hasCompactSupport (by
    have := continuous_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h
    have := continuous_floorFθ (θ := θ) (ω := ω) h
    fun_prop) (hasCompactSupport_posPart (M := M) fun x hx => ?_)
  have := (hM h (fun s _ => by simp) x hx).1
  linarith

lemma integrable_posPart_Rθ (h : ℝ → ℝ) :
    Integrable fun x => max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  refine Continuous.integrable_of_hasCompactSupport (by
    have := continuous_roofRθ (θ := θ) hP.nonempty h
    have := continuous_floorFθ (θ := θ) (ω := ω) h
    fun_prop) (hasCompactSupport_posPart (M := M) fun x hx => ?_)
  have := (hM h (fun s _ => by simp) x hx).2
  linarith

lemma measureReal_capHθ (h : ℝ → ℝ) :
    volume.real (capHθ θ ω Θ h) = ∫ x, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 :=
  measureReal_between_Icc (continuous_floorFθ h).measurable (continuous_roofUθ h).measurable
    (integrable_posPart_Uθ hP h)

lemma measureReal_nicheHθ (h : ℝ → ℝ) :
    volume.real (nicheHθ θ ω Θ hP.nonempty h) =
      ∫ x, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 :=
  measureReal_between_Ico (continuous_floorFθ h).measurable
    (continuous_roofRθ (θ := θ) hP.nonempty h).measurable (integrable_posPart_Rθ hP h)

theorem areaH_eqθ (h : ℝ → ℝ) :
    areaHθ θ ω Θ hP.nonempty h =
      volume.real (capHθ θ ω Θ h) - volume.real (nicheHθ θ ω Θ hP.nonempty h) := by
  rw [measureReal_capHθ hP, measureReal_nicheHθ hP, areaHθ, ← integral_sub
    (integrable_posPart_Uθ hP h) (integrable_posPart_Rθ hP h)]
  rfl
theorem polyAreaθ_eq_areaHθ {K : Set ℝ²} (hK : IsCapθ θ ω K) :
    polyAreaθ θ ω Θ K = areaHθ θ ω Θ hP.nonempty (supportFn K) := by
  rw [areaH_eqθ hP, ← polyCapθ_eq_capHθ hP hK, ← polyNicheθ_eq_nicheHθ hP hK, polyAreaθ]
  rfl

end Bound

/-! ## Pushing one support value -/

/-! ### The combined line family and its tie set -/

variable (θ ω Θ) in
/-- Index set of the combined family. -/
def famSθ : Finset (ℝ × ℕ) := diamondθFin θ ω Θ ×ˢ {0, 1}

variable (θ ω Θ) in
/-- The tie set of all defining lines of `C_Θ(h)` and `N_Θ(h)`. -/
def tieAllθ (h : ℝ → ℝ) : Set ℝ := tieSet (famSθ θ ω Θ) (famA h) famB

lemma mem_famSθ {s : ℝ} {k : ℕ} : (s, k) ∈ famSθ θ ω Θ ↔ s ∈ diamondθFin θ ω Θ ∧ k ≤ 1 := by
  simp only [famSθ, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

section Ties

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma affDistinct_famθ (h : ℝ → ℝ) : AffDistinct (famSθ θ ω Θ) (famA h) famB := by
  rintro ⟨s, k⟩ hq ⟨s', k'⟩ hq' hne
  rw [mem_famSθ] at hq hq'
  by_cases hss : s = s'
  · subst hss
    left
    have hk : k ≠ k' := fun hk => hne (by rw [hk])
    simp only [famA]
    intro heq
    rw [div_left_inj' (hP.sin_pos hq.1).ne'] at heq
    exact hk (by exact_mod_cast (by linarith : (k : ℝ) = k'))
  · right
    simp only [famB]
    exact fun h => hss (hP.cot_injOn hq.1 hq'.1 (neg_inj.1 h))

lemma tieAll_finiteθ (h : ℝ → ℝ) : (tieAllθ θ ω Θ h).Finite :=
  tieSet_finite (affDistinct_famθ hP h)

lemma volume_tieAllθ (h : ℝ → ℝ) : volume (tieAllθ θ ω Θ h) = 0 :=
  (tieAll_finiteθ hP h).measure_zero volume

variable {h : ℝ → ℝ} {x : ℝ}

omit hP in
lemma lineFn_neθ (hx : x ∉ tieAllθ θ ω Θ h) {s s' : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hs' : s' ∈ diamondθFin θ ω Θ) {k k' : ℕ} (hk : k ≤ 1) (hk' : k' ≤ 1) (hne : s ≠ s' ∨ k ≠ k') :
    lineFn s (h s - k) x ≠ lineFn s' (h s' - k') x := by
  intro heq
  refine hx ⟨(s, k), mem_famSθ.2 ⟨hs, hk⟩, (s', k'), mem_famSθ.2 ⟨hs', hk'⟩, ?_, ?_⟩
  · intro hq
    simp only [Prod.mk.injEq] at hq
    rcases hne with hne | hne
    · exact hne hq.1
    · exact hne hq.2
  · rw [famA_add_famB, famA_add_famB]
    exact heq

omit hP in
lemma lineFn_ne_00θ (hx : x ∉ tieAllθ θ ω Θ h) {s s' : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hs' : s' ∈ diamondθFin θ ω Θ) (hne : s ≠ s') : lineFn s (h s) x ≠ lineFn s' (h s') x := by
  simpa using lineFn_neθ hx hs hs' (k := 0) (k' := 0) (by omega) (by omega) (Or.inl hne)

omit hP in
lemma lineFn_ne_11θ (hx : x ∉ tieAllθ θ ω Θ h) {s s' : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hs' : s' ∈ diamondθFin θ ω Θ) (hne : s ≠ s') :
    lineFn s (h s - 1) x ≠ lineFn s' (h s' - 1) x := by
  simpa using lineFn_neθ hx hs hs' (k := 1) (k' := 1) le_rfl le_rfl (Or.inl hne)

omit hP in
lemma lineFn_ne_01θ (hx : x ∉ tieAllθ θ ω Θ h) {s s' : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hs' : s' ∈ diamondθFin θ ω Θ) : lineFn s (h s) x ≠ lineFn s' (h s' - 1) x := by
  simpa using lineFn_neθ hx hs hs' (k := 0) (k' := 1) (by omega) le_rfl (Or.inr (by omega))

end Ties

/-! ### Each graph selects one line -/

lemma roofU_memθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ diamondθFin θ ω Θ, roofUθ θ ω Θ h x = lineFn s (h s) x :=
  (diamondθFin θ ω Θ).exists_mem_eq_inf' (diamondθFin_nonempty θ ω Θ) fun s => lineFn s (h s) x

lemma floorF_memθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ fanθFin θ ω, floorFθ θ ω h x = lineFn s (h s - 1) x :=
  (fanθFin θ ω).exists_mem_eq_sup' (fanθFin_nonempty θ ω) fun s => lineFn s (h s - 1) x

lemma roofR_memθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (x : ℝ) :
    ∃ t ∈ Θ, ∃ r, (r = al θ t ∨ r = be t) ∧ roofRθ θ Θ hΘ h x = lineFn r (h r - 1) x := by
  obtain ⟨t, ht, he⟩ := Θ.exists_mem_eq_sup' hΘ
    fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)
  refine ⟨t, ht, ?_⟩
  rcases min_choice (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)
    with hm | hm
  · exact ⟨_, Or.inl rfl, he.trans hm⟩
  · exact ⟨_, Or.inr rfl, he.trans hm⟩

lemma roofR_mem'θ (hP : PolySetupθ θ ω Θ) (h : ℝ → ℝ) (x : ℝ) :
    ∃ r ∈ diamondθFin θ ω Θ, r ∉ fanθFin θ ω ∧ roofRθ θ Θ hP.nonempty h x = lineFn r (h r - 1) x := by
  obtain ⟨t, ht, r, hr, he⟩ := roofR_memθ hP.nonempty h x
  rcases hr with rfl | rfl
  · exact ⟨_, al_mem_diamondθFin ht, fun hs => hP.al_ne_fan ht hs rfl, he⟩
  · exact ⟨_, be_mem_diamondθFin ht, fun hs => hP.be_ne_fan ht hs rfl, he⟩

/-! ### Active sets, `σ` and `τ` -/

variable (θ ω Θ) in
/-- Where the cap roof uses the line with normal `t`. -/
def actUθ (h : ℝ → ℝ) (t : ℝ) : Set ℝ := {x | roofUθ θ ω Θ h x = lineFn t (h t) x}

variable (θ ω) in
/-- Where the fan floor uses the line with normal `t`. -/
def actFθ (h : ℝ → ℝ) (t : ℝ) : Set ℝ := {x | floorFθ θ ω h x = lineFn t (h t - 1) x}

variable (θ Θ) in
/-- Where the niche roof uses the line with normal `t`. -/
def actRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {x | roofRθ θ Θ hΘ h x = lineFn t (h t - 1) x}

variable (θ ω Θ) in
/-- `I = {f < U}`: the projection of the (open) cap. -/
def posUθ (h : ℝ → ℝ) : Set ℝ := {x | floorFθ θ ω h x < roofUθ θ ω Θ h x}

variable (θ ω Θ) in
/-- `J = {f < R}`: the projection of the niche. -/
def posRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : Set ℝ := {x | floorFθ θ ω h x < roofRθ θ Θ hΘ h x}

variable (θ ω Θ) in
/-- `σ(t)`: the length of the cap edge with normal `t` (`|{x ∈ I : U = ℓ_t}| / sin t`). -/
def sigmaHθ (h : ℝ → ℝ) (t : ℝ) : ℝ := volume.real (actUθ θ ω Θ h t ∩ posUθ θ ω Θ h) / sin t

variable (θ ω Θ) in
/-- `τ(t)`: the total length of the edges of the niche polyline with normal `t`. -/
def tauHθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (volume.real (actRθ θ Θ hΘ h t ∩ posRθ θ ω Θ hΘ h) + volume.real (actFθ θ ω h t ∩ posUθ θ ω Θ h) -
    volume.real (actFθ θ ω h t ∩ posRθ θ ω Θ hΘ h)) / sin t

variable (θ ω Θ) in
/-- The `ε`-derivative of `areaIntegrandθ` (see `hasDerivAt_areaIntegrand_pushθ`). -/
def dIntegrandθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (posUθ θ ω Θ h).indicator (fun x => (actUθ θ ω Θ h t).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t).indicator (fun _ => (sin t)⁻¹) x) x -
    (posRθ θ ω Θ hΘ h).indicator (fun x => (actRθ θ Θ hΘ h t).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t).indicator (fun _ => (sin t)⁻¹) x) x

lemma isOpen_posUθ (h : ℝ → ℝ) : IsOpen (posUθ θ ω Θ h) :=
  isOpen_lt (continuous_floorFθ h) (continuous_roofUθ h)

lemma isOpen_posRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : IsOpen (posRθ θ ω Θ hΘ h) :=
  isOpen_lt (continuous_floorFθ h) (continuous_roofRθ (θ := θ) hΘ h)

lemma isClosed_actUθ (h : ℝ → ℝ) (t : ℝ) : IsClosed (actUθ θ ω Θ h t) :=
  isClosed_eq (continuous_roofUθ h) (continuous_lineFn _ _)

lemma isClosed_actFθ (h : ℝ → ℝ) (t : ℝ) : IsClosed (actFθ θ ω h t) :=
  isClosed_eq (continuous_floorFθ h) (continuous_lineFn _ _)

lemma isClosed_actRθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t : ℝ) : IsClosed (actRθ θ Θ hΘ h t) :=
  isClosed_eq (continuous_roofRθ (θ := θ) hΘ h) (continuous_lineFn _ _)

/-! ### Differentiating the graphs in `ε` -/

lemma continuous_roofU_pushθ (h : ℝ → ℝ) (t x : ℝ) :
    Continuous fun ε => roofUθ θ ω Θ (pushH h t ε) x :=
  Continuous.finset_inf'_apply (diamondθFin_nonempty θ ω Θ) fun s _ => by
    simpa using continuous_lineFn_pushH h t x s 0

lemma continuous_floorF_pushθ (h : ℝ → ℝ) (t x : ℝ) :
    Continuous fun ε => floorFθ θ ω (pushH h t ε) x :=
  Continuous.finset_sup'_apply (fanθFin_nonempty θ ω) fun s _ => continuous_lineFn_pushH h t x s 1

lemma continuous_roofR_pushθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t x : ℝ) :
    Continuous fun ε => roofRθ θ Θ hΘ (pushH h t ε) x :=
  Continuous.finset_sup'_apply hΘ fun τ _ =>
    (continuous_lineFn_pushH h t x (al θ τ) 1).min (continuous_lineFn_pushH h t x (be τ) 1)

section DerivEps

variable (hP : PolySetupθ θ ω Θ) {h : ℝ → ℝ} {t x : ℝ}
include hP

omit hP in
lemma zero_not_mem_tieSet_epsθ (hx : x ∉ tieAllθ θ ω Θ h) :
    (0 : ℝ) ∉ tieSet (famSθ θ ω Θ) (epsA h x) (epsB t) := by
  rintro ⟨⟨s, k⟩, hq, ⟨s', k'⟩, hq', hne, heq⟩
  apply hx
  refine ⟨(s, k), hq, (s', k'), hq', hne, ?_⟩
  simp only [mul_zero, add_zero, epsA] at heq
  rw [famA_add_famB, famA_add_famB]
  exact heq

omit hP in
lemma selUθ (h : ℝ → ℝ) (t x : ℝ) : ∀ ε, ∃ q ∈ famSθ θ ω Θ,
    ε ∈ activeSet (fun ε => roofUθ θ ω Θ (pushH h t ε) x) (epsA h x) (epsB t) q := by
  intro ε
  obtain ⟨s, hs, he⟩ := roofU_memθ (θ := θ) (ω := ω) (Θ := Θ) (pushH h t ε) x
  refine ⟨(s, 0), mem_famSθ.2 ⟨hs, Nat.zero_le _⟩, ?_⟩
  show roofUθ θ ω Θ (pushH h t ε) x = epsA h x (s, 0) + epsB t (s, 0) * ε
  rw [← lineFn_pushH_eq, he]
  simp

omit hP in
lemma selFθ (h : ℝ → ℝ) (t x : ℝ) : ∀ ε, ∃ q ∈ famSθ θ ω Θ,
    ε ∈ activeSet (fun ε => floorFθ θ ω (pushH h t ε) x) (epsA h x) (epsB t) q := by
  intro ε
  obtain ⟨s, hs, he⟩ := floorF_memθ (θ := θ) (ω := ω) (pushH h t ε) x
  refine ⟨(s, 1), mem_famSθ.2 ⟨mem_diamondθFin_of_fan hs, le_rfl⟩, ?_⟩
  show floorFθ θ ω (pushH h t ε) x = epsA h x (s, 1) + epsB t (s, 1) * ε
  rw [← lineFn_pushH_eq, he]
  simp

lemma selRθ (h : ℝ → ℝ) (t x : ℝ) : ∀ ε, ∃ q ∈ famSθ θ ω Θ,
    ε ∈ activeSet (fun ε => roofRθ θ Θ hP.nonempty (pushH h t ε) x) (epsA h x) (epsB t) q := by
  intro ε
  obtain ⟨r, hr, -, he⟩ := roofR_mem'θ hP (pushH h t ε) x
  refine ⟨(r, 1), mem_famSθ.2 ⟨hr, le_rfl⟩, ?_⟩
  show roofRθ θ Θ hP.nonempty (pushH h t ε) x = epsA h x (r, 1) + epsB t (r, 1) * ε
  rw [← lineFn_pushH_eq, he]
  simp

omit hP in
lemma hasDerivAt_roofU_pushθ (ht : t ∈ diamondθFin θ ω Θ) (hx : x ∉ tieAllθ θ ω Θ h) :
    HasDerivAt (fun ε => roofUθ θ ω Θ (pushH h t ε) x)
      ((actUθ θ ω Θ h t).indicator (fun _ => (sin t)⁻¹) x) 0 := by
  obtain ⟨s₀, hs₀, he⟩ := roofU_memθ (θ := θ) (ω := ω) (Θ := Θ) h x
  have hact : (0 : ℝ) ∈ activeSet (fun ε => roofUθ θ ω Θ (pushH h t ε) x) (epsA h x) (epsB t)
      (s₀, 0) := by
    show roofUθ θ ω Θ (pushH h t 0) x = epsA h x (s₀, 0) + epsB t (s₀, 0) * 0
    simp [he, epsA]
  have hd := hasDerivAt_of_selection (continuous_roofU_pushθ h t x) (selUθ h t x)
    (zero_not_mem_tieSet_epsθ hx) (mem_famSθ.2 ⟨hs₀, Nat.zero_le _⟩) hact
  convert hd using 1
  simp only [epsB]
  by_cases hst : s₀ = t
  · subst hst
    rw [if_pos rfl, indicator_of_mem (show x ∈ actUθ θ ω Θ h s₀ from he)]
  · rw [if_neg hst, indicator_of_notMem]
    intro hxt
    exact lineFn_ne_00θ hx hs₀ ht hst (he.symm.trans hxt)

omit hP in
lemma hasDerivAt_floorF_pushθ (ht : t ∈ diamondθFin θ ω Θ) (hx : x ∉ tieAllθ θ ω Θ h) :
    HasDerivAt (fun ε => floorFθ θ ω (pushH h t ε) x)
      ((actFθ θ ω h t).indicator (fun _ => (sin t)⁻¹) x) 0 := by
  obtain ⟨s₀, hs₀, he⟩ := floorF_memθ (θ := θ) (ω := ω) h x
  have hact : (0 : ℝ) ∈ activeSet (fun ε => floorFθ θ ω (pushH h t ε) x) (epsA h x) (epsB t)
      (s₀, 1) := by
    show floorFθ θ ω (pushH h t 0) x = epsA h x (s₀, 1) + epsB t (s₀, 1) * 0
    simp [he, epsA]
  have hd := hasDerivAt_of_selection (continuous_floorF_pushθ h t x) (selFθ (Θ := Θ) h t x)
    (zero_not_mem_tieSet_epsθ hx) (mem_famSθ.2 ⟨mem_diamondθFin_of_fan hs₀, le_rfl⟩) hact
  convert hd using 1
  simp only [epsB]
  by_cases hst : s₀ = t
  · subst hst
    rw [if_pos rfl, indicator_of_mem (show x ∈ actFθ θ ω h s₀ from he)]
  · rw [if_neg hst, indicator_of_notMem]
    intro hxt
    exact lineFn_ne_11θ hx (mem_diamondθFin_of_fan hs₀) ht hst (he.symm.trans hxt)

lemma hasDerivAt_roofR_pushθ (ht : t ∈ diamondθFin θ ω Θ) (hx : x ∉ tieAllθ θ ω Θ h) :
    HasDerivAt (fun ε => roofRθ θ Θ hP.nonempty (pushH h t ε) x)
      ((actRθ θ Θ hP.nonempty h t).indicator (fun _ => (sin t)⁻¹) x) 0 := by
  obtain ⟨r₀, hr₀, -, he⟩ := roofR_mem'θ hP h x
  have hact : (0 : ℝ) ∈ activeSet (fun ε => roofRθ θ Θ hP.nonempty (pushH h t ε) x) (epsA h x)
      (epsB t) (r₀, 1) := by
    show roofRθ θ Θ hP.nonempty (pushH h t 0) x = epsA h x (r₀, 1) + epsB t (r₀, 1) * 0
    simp [he, epsA]
  have hd := hasDerivAt_of_selection (continuous_roofR_pushθ (θ := θ) hP.nonempty h t x) (selRθ hP h t x)
    (zero_not_mem_tieSet_epsθ hx) (mem_famSθ.2 ⟨hr₀, le_rfl⟩) hact
  convert hd using 1
  simp only [epsB]
  by_cases hst : r₀ = t
  · subst hst
    rw [if_pos rfl, indicator_of_mem (show x ∈ actRθ θ Θ hP.nonempty h r₀ from he)]
  · rw [if_neg hst, indicator_of_notMem]
    intro hxt
    exact lineFn_ne_11θ hx hr₀ ht hst (he.symm.trans hxt)

omit hP in
lemma roofU_ne_floorFθ (hx : x ∉ tieAllθ θ ω Θ h) : roofUθ θ ω Θ h x ≠ floorFθ θ ω h x := by
  obtain ⟨s₀, hs₀, he⟩ := roofU_memθ (θ := θ) (ω := ω) (Θ := Θ) h x
  obtain ⟨σ₀, hσ₀, hf⟩ := floorF_memθ (θ := θ) (ω := ω) h x
  rw [he, hf]
  exact lineFn_ne_01θ hx hs₀ (mem_diamondθFin_of_fan hσ₀)

lemma roofR_ne_floorFθ (hx : x ∉ tieAllθ θ ω Θ h) : roofRθ θ Θ hP.nonempty h x ≠ floorFθ θ ω h x := by
  obtain ⟨r₀, hr₀, hr₀f, he⟩ := roofR_mem'θ hP h x
  obtain ⟨σ₀, hσ₀, hf⟩ := floorF_memθ (θ := θ) (ω := ω) h x
  rw [he, hf]
  exact lineFn_ne_11θ hx hr₀ (mem_diamondθFin_of_fan hσ₀) fun h => hr₀f (h ▸ hσ₀)

/-- The pointwise `ε`-derivative of the area integrand off the tie set. -/
theorem hasDerivAt_areaIntegrand_pushθ (ht : t ∈ diamondθFin θ ω Θ) (hx : x ∉ tieAllθ θ ω Θ h) :
    HasDerivAt (fun ε => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x)
      (dIntegrandθ θ ω Θ hP.nonempty h t x) 0 := by
  have hU := hasDerivAt_roofU_pushθ ht hx
  have hF := hasDerivAt_floorF_pushθ ht hx
  have hR := hasDerivAt_roofR_pushθ hP ht hx
  have h1 : HasDerivAt (fun ε => max (roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x) 0)
      ((posUθ θ ω Θ h).indicator (fun x => (actUθ θ ω Θ h t).indicator (fun _ => (sin t)⁻¹) x -
        (actFθ θ ω h t).indicator (fun _ => (sin t)⁻¹) x) x) 0 := by
    rcases lt_or_gt_of_ne (roofU_ne_floorFθ hx) with hlt | hlt
    · rw [indicator_of_notMem (show x ∉ posUθ θ ω Θ h from fun h' => (lt_asymm hlt) h')]
      exact hasDerivAt_max_zero_of_neg (hU.sub hF) (by simpa using hlt)
    · rw [indicator_of_mem (show x ∈ posUθ θ ω Θ h from hlt)]
      exact hasDerivAt_max_zero_of_pos (hU.sub hF) (by simpa using hlt)
  have h2 : HasDerivAt
      (fun ε => max (roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x) 0)
      ((posRθ θ ω Θ hP.nonempty h).indicator
        (fun x => (actRθ θ Θ hP.nonempty h t).indicator (fun _ => (sin t)⁻¹) x -
          (actFθ θ ω h t).indicator (fun _ => (sin t)⁻¹) x) x) 0 := by
    rcases lt_or_gt_of_ne (roofR_ne_floorFθ hP hx) with hlt | hlt
    · rw [indicator_of_notMem (show x ∉ posRθ θ ω Θ hP.nonempty h from
        fun h' => (lt_asymm hlt) h')]
      exact hasDerivAt_max_zero_of_neg (hR.sub hF) (by simpa using hlt)
    · rw [indicator_of_mem (show x ∈ posRθ θ ω Θ hP.nonempty h from hlt)]
      exact hasDerivAt_max_zero_of_pos (hR.sub hF) (by simpa using hlt)
  exact h1.sub h2

end DerivEps

/-! ### The derivative of `A_Θ` (G2) -/

section DerivArea

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma abs_lineFn_push_subθ {h : ℝ → ℝ} {t s : ℝ} (ht : t ∈ diamondθFin θ ω Θ)
    (hs : s ∈ diamondθFin θ ω Θ) (c ε ε' x : ℝ) :
    |lineFn s (pushH h t ε s - c) x - lineFn s (pushH h t ε' s - c) x| ≤ |ε - ε'| / sin t := by
  rw [abs_lineFn_sub_lineFn (hP.sin_pos hs), pushH_apply, pushH_apply]
  by_cases hst : s = t
  · subst hst
    simp only [if_true]
    rw [show h s + ε - c - (h s + ε' - c) = ε - ε' by ring]
  · simp only [hst, if_false]
    rw [show h s + 0 - c - (h s + 0 - c) = 0 by ring, abs_zero, zero_div]
    exact div_nonneg (abs_nonneg _) (hP.sin_pos ht).le

theorem abs_areaIntegrand_push_subθ (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ diamondθFin θ ω Θ)
    (ε ε' x : ℝ) :
    |areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x -
        areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε') x| ≤ 4 / sin t * |ε - ε'| := by
  set c := |ε - ε'| / sin t with hc
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) (hP.sin_pos ht).le
  have hU : |roofUθ θ ω Θ (pushH h t ε) x - roofUθ θ ω Θ (pushH h t ε') x| ≤ c :=
    abs_inf'_sub_inf'_le _ fun s hs => by
      simpa using abs_lineFn_push_subθ hP (h := h) ht hs 0 ε ε' x
  have hF : |floorFθ θ ω (pushH h t ε) x - floorFθ θ ω (pushH h t ε') x| ≤ c :=
    abs_sup'_sub_sup'_le _ fun s hs => abs_lineFn_push_subθ hP ht (mem_diamondθFin_of_fan hs) 1 ε ε' x
  have hR : |roofRθ θ Θ hP.nonempty (pushH h t ε) x - roofRθ θ Θ hP.nonempty (pushH h t ε') x| ≤ c :=
    abs_sup'_sub_sup'_le _ fun τ hτ =>
      (abs_min_sub_min_le_max _ _ _ _).trans (max_le
        (abs_lineFn_push_subθ hP ht (al_mem_diamondθFin hτ) 1 ε ε' x)
        (abs_lineFn_push_subθ hP ht (be_mem_diamondθFin hτ) 1 ε ε' x))
  have h1 := abs_max_sub_max_le_abs (roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x)
    (roofUθ θ ω Θ (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) 0
  have h2 := abs_max_sub_max_le_abs
    (roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x)
    (roofRθ θ Θ hP.nonempty (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) 0
  have h3 : 4 / sin t * |ε - ε'| = 4 * c := by rw [hc]; ring
  rw [h3]
  unfold areaIntegrandθ
  have e1 : |roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x -
      (roofUθ θ ω Θ (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x)| ≤ 2 * c := by
    rw [show roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x -
      (roofUθ θ ω Θ (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) =
      (roofUθ θ ω Θ (pushH h t ε) x - roofUθ θ ω Θ (pushH h t ε') x) -
      (floorFθ θ ω (pushH h t ε) x - floorFθ θ ω (pushH h t ε') x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have e2 : |roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x -
      (roofRθ θ Θ hP.nonempty (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x)| ≤ 2 * c := by
    rw [show roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x -
      (roofRθ θ Θ hP.nonempty (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) =
      (roofRθ θ Θ hP.nonempty (pushH h t ε) x - roofRθ θ Θ hP.nonempty (pushH h t ε') x) -
      (floorFθ θ ω (pushH h t ε) x - floorFθ θ ω (pushH h t ε') x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  set A := max (roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x) 0
  set A' := max (roofUθ θ ω Θ (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) 0
  set B := max (roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x) 0
  set B' := max (roofRθ θ Θ hP.nonempty (pushH h t ε') x - floorFθ θ ω (pushH h t ε') x) 0
  rw [show A - B - (A' - B') = (A - A') - (B - B') by ring]
  exact (abs_sub _ _).trans (by linarith)

omit hP in
lemma posU_subset_windowθ {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x, M ≤ |x| → roofUθ θ ω Θ h x ≤ floorFθ θ ω h x) : posUθ θ ω Θ h ⊆ Icc (-M) M := by
  intro x hx
  by_contra hxM
  have : M ≤ |x| := by
    by_contra hlt
    exact hxM (abs_le.1 (not_le.1 hlt).le)
  exact (not_lt.2 (hM x this)) hx

lemma posR_subset_windowθ {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x, M ≤ |x| → roofRθ θ Θ hP.nonempty h x ≤ floorFθ θ ω h x) :
    posRθ θ ω Θ hP.nonempty h ⊆ Icc (-M) M := by
  intro x hx
  by_contra hxM
  have : M ≤ |x| := by
    by_contra hlt
    exact hxM (abs_le.1 (not_le.1 hlt).le)
  exact (not_lt.2 (hM x this)) hx

lemma dIntegrand_eqθ (h : ℝ → ℝ) (t : ℝ) :
    dIntegrandθ θ ω Θ hP.nonempty h t = fun x =>
      (actUθ θ ω Θ h t ∩ posUθ θ ω Θ h).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t ∩ posUθ θ ω Θ h).indicator (fun _ => (sin t)⁻¹) x -
      ((actRθ θ Θ hP.nonempty h t ∩ posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t ∩ posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (sin t)⁻¹) x) := by
  funext x
  simp only [dIntegrandθ]
  rw [indicator_sub_indicator (posUθ θ ω Θ h) (actUθ θ ω Θ h t) (actFθ θ ω h t) ((sin t)⁻¹),
    indicator_sub_indicator (posRθ θ ω Θ hP.nonempty h) (actRθ θ Θ hP.nonempty h t) (actFθ θ ω h t)
      ((sin t)⁻¹)]

theorem integral_dIntegrandθ (h : ℝ → ℝ) (t : ℝ) :
    ∫ x, dIntegrandθ θ ω Θ hP.nonempty h t x = sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  have hM' := hM h (fun s _ => by simp)
  have hU := posU_subset_windowθ fun x hx => (hM' x hx).1
  have hR := posR_subset_windowθ hP fun x hx => (hM' x hx).2
  have hfin : ∀ {A B : Set ℝ}, B ⊆ Icc (-M) M → volume (A ∩ B) ≠ ⊤ := fun hB =>
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (inter_subset_right.trans hB))
  have hmU := (isOpen_posUθ (θ := θ) (ω := ω) (Θ := Θ) h).measurableSet
  have hmR := (isOpen_posRθ (θ := θ) (ω := ω) hP.nonempty h).measurableSet
  have hm1 := ((isClosed_actUθ (θ := θ) (ω := ω) (Θ := Θ) h t).measurableSet).inter hmU
  have hm2 := ((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmU
  have hm3 := ((isClosed_actRθ (θ := θ) hP.nonempty h t).measurableSet).inter hmR
  have hm4 := ((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmR
  have hi : ∀ {S : Set ℝ}, MeasurableSet S → volume S ≠ ⊤ →
      Integrable (S.indicator fun _ => (sin t)⁻¹) := fun hS hSf =>
    (integrableOn_const hSf).integrable_indicator hS
  have i1 := hi hm1 (hfin hU)
  have i2 := hi hm2 (hfin hU)
  have i3 := hi hm3 (hfin hR)
  have i4 := hi hm4 (hfin hR)
  have i12 : Integrable fun x =>
      (actUθ θ ω Θ h t ∩ posUθ θ ω Θ h).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t ∩ posUθ θ ω Θ h).indicator (fun _ => (sin t)⁻¹) x := i1.sub i2
  have i34 : Integrable fun x =>
      (actRθ θ Θ hP.nonempty h t ∩ posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (sin t)⁻¹) x -
      (actFθ θ ω h t ∩ posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (sin t)⁻¹) x := i3.sub i4
  simp only [dIntegrand_eqθ hP]
  rw [integral_sub i12 i34, integral_sub i1 i2,
    integral_sub i3 i4, integral_indicator_const _ hm1, integral_indicator_const _ hm2,
    integral_indicator_const _ hm3, integral_indicator_const _ hm4]
  simp only [sigmaHθ, tauHθ, smul_eq_mul]
  ring

/-- **G2 (replaces Thm 3.1.2 and Lemma 3.4.7).** The two-sided derivative of
`ε ↦ A_Θ(h + ε e_t)` at `0` is `σ(t) - τ(t)`. -/
theorem hasDerivAt_areaH_pushθ (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ diamondθFin θ ω Θ) :
    HasDerivAt (fun ε => areaHθ θ ω Θ hP.nonempty (pushH h t ε))
      (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) 0 := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  have hsin := hP.sin_pos ht
  have hzero : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ∀ x, M ≤ |x| →
      areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x = 0 := by
    intro ε hε x hx
    have hε' : |ε| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      exact hε.le
    have := hM (pushH h t ε) (fun s _ => (abs_pushH_sub h t ε s).trans hε') x hx
    exact areaIntegrand_eq_zeroθ hP this.1 this.2
  set bound : ℝ → ℝ := (Icc (-M) M).indicator fun _ => 4 / sin t with hbound
  have hmeas' : Measurable (dIntegrandθ θ ω Θ hP.nonempty h t) := by
    rw [dIntegrand_eqθ hP]
    have hmU := (isOpen_posUθ (θ := θ) (ω := ω) (Θ := Θ) h).measurableSet
    have hmR := (isOpen_posRθ (θ := θ) (ω := ω) hP.nonempty h).measurableSet
    refine ((Measurable.indicator measurable_const
      (((isClosed_actUθ (θ := θ) (ω := ω) (Θ := Θ) h t).measurableSet).inter hmU)).sub
      (Measurable.indicator measurable_const
      (((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmU))).sub
      ((Measurable.indicator measurable_const
      (((isClosed_actRθ (θ := θ) hP.nonempty h t).measurableSet).inter hmR)).sub
      (Measurable.indicator measurable_const
      (((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmR)))
  have hint0 : Integrable (areaIntegrandθ θ ω Θ hP.nonempty (pushH h t 0)) := by
    rw [pushH_zero]
    exact (integrable_posPart_Uθ hP h).sub (integrable_posPart_Rθ hP h)
  have hlip : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (bound x))
      (fun ε => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x) (Metric.ball 0 1) := by
    refine Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun ε hε ε' hε' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs]
    by_cases hx : x ∈ Icc (-M) M
    · rw [hbound, indicator_of_mem hx, abs_of_pos (div_pos four_pos hsin)]
      exact abs_areaIntegrand_push_subθ hP h ht ε ε' x
    · have hx' : M ≤ |x| := by
        by_contra hlt
        exact hx (abs_le.1 (not_le.1 hlt).le)
      rw [hzero ε hε x hx', hzero ε' hε' x hx', sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbint : Integrable bound :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hdiff : ∀ᵐ x ∂volume, HasDerivAt
      (fun ε => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x)
      (dIntegrandθ θ ω Θ hP.nonempty h t x) 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (volume_tieAllθ hP h)
    exact this.mono fun x hx => hasDerivAt_areaIntegrand_pushθ hP ht hx
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun ε => (continuous_areaIntegrandθ hP.nonempty _).aestronglyMeasurable)
    hint0 hmeas'.aestronglyMeasurable hlip hbint hdiff
  rw [← integral_dIntegrandθ hP h t]
  exact key.2

end DerivArea

/-! ### The identity `Σ (σ(t) - τ(t)) sin t = 0` (G3) -/

section Balance

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma affDistinct0θ (h : ℝ → ℝ) : AffDistinct (diamondθFin θ ω Θ) (famA0 h) famBs := by
  intro s hs s' hs' hne
  exact Or.inr fun hb => hne (hP.cot_injOn hs hs' (neg_inj.1 hb))

lemma affDistinct1θ (h : ℝ → ℝ) : AffDistinct (diamondθFin θ ω Θ) (famA1 h) famBs := by
  intro s hs s' hs' hne
  exact Or.inr fun hb => hne (hP.cot_injOn hs hs' (neg_inj.1 hb))

omit hP in
lemma actU_eqθ (h : ℝ → ℝ) (t : ℝ) :
    actUθ θ ω Θ h t = activeSet (roofUθ θ ω Θ h) (famA0 h) famBs t := by
  ext x; simp only [actUθ, activeSet, mem_ofPred_eq, famA0_add]

omit hP in
lemma actF_eqθ (h : ℝ → ℝ) (t : ℝ) :
    actFθ θ ω h t = activeSet (floorFθ θ ω h) (famA1 h) famBs t := by
  ext x; simp only [actFθ, activeSet, mem_ofPred_eq, famA1_add]

omit hP in
lemma actR_eqθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (t : ℝ) :
    actRθ θ Θ hΘ h t = activeSet (roofRθ θ Θ hΘ h) (famA1 h) famBs t := by
  ext x; simp only [actRθ, activeSet, mem_ofPred_eq, famA1_add]

omit hP in
lemma selection_roofUθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ diamondθFin θ ω Θ, x ∈ activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s := by
  obtain ⟨s, hs, he⟩ := roofU_memθ (θ := θ) (ω := ω) (Θ := Θ) h x
  exact ⟨s, hs, by rw [← actU_eqθ]; exact he⟩

omit hP in
lemma selection_floorFθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ diamondθFin θ ω Θ, x ∈ activeSet (floorFθ θ ω h) (famA1 h) famBs s := by
  obtain ⟨s, hs, he⟩ := floorF_memθ (θ := θ) (ω := ω) h x
  exact ⟨s, mem_diamondθFin_of_fan hs, by rw [← actF_eqθ]; exact he⟩

lemma selection_roofRθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ diamondθFin θ ω Θ, x ∈ activeSet (roofRθ θ Θ hP.nonempty h) (famA1 h) famBs s := by
  obtain ⟨r, hr, -, he⟩ := roofR_mem'θ hP h x
  exact ⟨r, hr, by rw [← actR_eqθ]; exact he⟩

omit hP in
lemma measurableSet_posUθ (h : ℝ → ℝ) : MeasurableSet (posUθ θ ω Θ h) :=
  (isOpen_posUθ h).measurableSet

lemma measurableSet_posRθ (h : ℝ → ℝ) : MeasurableSet (posRθ θ ω Θ hP.nonempty h) :=
  (isOpen_posRθ hP.nonempty h).measurableSet

lemma volume_posU_ne_topθ (h : ℝ → ℝ) : volume (posUθ θ ω Θ h) ≠ ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  exact ne_top_of_le_ne_top measure_Icc_lt_top.ne
    (measure_mono (posU_subset_windowθ fun x hx => (hM h (fun s _ => by simp) x hx).1))

lemma volume_posR_ne_topθ (h : ℝ → ℝ) : volume (posRθ θ ω Θ hP.nonempty h) ≠ ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  exact ne_top_of_le_ne_top measure_Icc_lt_top.ne
    (measure_mono (posR_subset_windowθ hP fun x hx => (hM h (fun s _ => by simp) x hx).2))

lemma sum_measureReal_actUθ (h : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤) :
    ∑ t ∈ diamondθFin θ ω Θ, volume.real (actUθ θ ω Θ h t ∩ A) = volume.real A := by
  simp only [actU_eqθ]
  exact sum_measureReal_activeSet_inter (affDistinct0θ hP h) (continuous_roofUθ h)
    (selection_roofUθ h) hA hAf

lemma sum_measureReal_actFθ (h : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤) :
    ∑ t ∈ diamondθFin θ ω Θ, volume.real (actFθ θ ω h t ∩ A) = volume.real A := by
  simp only [actF_eqθ]
  exact sum_measureReal_activeSet_inter (affDistinct1θ hP h) (continuous_floorFθ h)
    (selection_floorFθ h) hA hAf

lemma sum_measureReal_actRθ (h : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤) :
    ∑ t ∈ diamondθFin θ ω Θ, volume.real (actRθ θ Θ hP.nonempty h t ∩ A) = volume.real A := by
  simp only [actR_eqθ]
  exact sum_measureReal_activeSet_inter (affDistinct1θ hP h) (continuous_roofRθ (θ := θ) hP.nonempty h)
    (selection_roofRθ hP h) hA hAf

theorem sum_sigmaHθ (h : ℝ → ℝ) :
    ∑ t ∈ diamondθFin θ ω Θ, sigmaHθ θ ω Θ h t * sin t = volume.real (posUθ θ ω Θ h) := by
  rw [← sum_measureReal_actUθ hP h (measurableSet_posUθ h) (volume_posU_ne_topθ hP h)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [sigmaHθ, div_mul_cancel₀ _ (hP.sin_pos ht).ne']

theorem sum_tauHθ (h : ℝ → ℝ) :
    ∑ t ∈ diamondθFin θ ω Θ, tauHθ θ ω Θ hP.nonempty h t * sin t = volume.real (posUθ θ ω Θ h) := by
  have e : ∀ t ∈ diamondθFin θ ω Θ, tauHθ θ ω Θ hP.nonempty h t * sin t =
      volume.real (actRθ θ Θ hP.nonempty h t ∩ posRθ θ ω Θ hP.nonempty h) +
      volume.real (actFθ θ ω h t ∩ posUθ θ ω Θ h) -
      volume.real (actFθ θ ω h t ∩ posRθ θ ω Θ hP.nonempty h) := fun t ht => by
    rw [tauHθ, div_mul_cancel₀ _ (hP.sin_pos ht).ne']
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_measureReal_actRθ hP h (measurableSet_posRθ hP h) (volume_posR_ne_topθ hP h),
    sum_measureReal_actFθ hP h (measurableSet_posUθ h) (volume_posU_ne_topθ hP h),
    sum_measureReal_actFθ hP h (measurableSet_posRθ hP h) (volume_posR_ne_topθ hP h)]
  ring

/-- **G3 (replaces Lemma 3.4.6).** -/
theorem sum_sigmaH_sub_tauHθ (h : ℝ → ℝ) :
    ∑ t ∈ diamondθFin θ ω Θ, (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * sin t = 0 := by
  have e : ∀ t ∈ diamondθFin θ ω Θ, (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * sin t =
      sigmaHθ θ ω Θ h t * sin t - tauHθ θ ω Θ hP.nonempty h t * sin t := fun t _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_sigmaHθ hP, sum_tauHθ hP, sub_self]

/-- If `h` is not balanced, some angle has `σ(t) > τ(t)`. -/
theorem exists_tauH_lt_sigmaHθ (h : ℝ → ℝ)
    (hne : ∃ t ∈ diamondθFin θ ω Θ, sigmaHθ θ ω Θ h t ≠ tauHθ θ ω Θ hP.nonempty h t) :
    ∃ t ∈ diamondθFin θ ω Θ, tauHθ θ ω Θ hP.nonempty h t < sigmaHθ θ ω Θ h t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, hne'⟩ := hne
  have hzero := sum_sigmaH_sub_tauHθ hP h
  have hnonpos : ∀ t ∈ diamondθFin θ ω Θ,
      (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * sin t ≤ 0 := fun t ht =>
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hcon t ht]) (hP.sin_pos ht).le
  have := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hzero t₀ ht₀
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hne' (by linarith [sub_eq_zero.1 h1])
  · exact absurd h1 (hP.sin_pos ht₀).ne'

end Balance

end AngledSofa.Acute
