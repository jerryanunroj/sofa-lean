import SofaProof.OnePhase.Main
import SofaProof.Acute.Interfaces

/-!
# Theorem 8.1.3 (Tightness), second sentence, and (WI) of the one-phase cap

**Theorem 8.1.3** says: for `0 < θ ≤ φ*` the set `S_θ = K_θ ∖ N(K_θ)` is a moving sofa of area
exactly `A₁(θ)`, and its cap satisfies (WI). For `φ* < θ < π/2`, `K_θ` still contains its niche,
but the inner walls cut away additional area beyond the corner path, so `A(K_θ) < A₁(θ)`.

The first sentence (moving sofa and area) is `OnePhase.onePhaseSofa_spec`. As there, the cap
`K_θ` is the set `OnePhase.cap θ`, written in the frame of the acute hallway (outer corner
`y(0) = (tan(θ/2), 1)`), with outer corner `y(t) = (Y₁(t), Y₂(t))` and inner corner
`q(t) = (Q₁(t), Q₂(t))` of (8.10). This file connects that set to the general definitions of
Chapter 5 and proves:

* `thm813_supportFn_al`, `thm813_supportFn_be`: the support function of `K_θ` at `α(t)`, `β(t)`
  is `y(t) · u_α(t)`, `y(t) · u_β(t)`, attained at the contacts `c_α(t)`, `c_β(t)`;
* `thm813_mem_wedgeS`, `thm813_nicheθ_eq`, `thm813_innerC`: hence `W_{K_θ}(t)` is the wedge of
  the one-phase hallway, `q_{K_θ}(t) = q(t)`, and `N(K_θ)` (Definition 5.3.5) is the union of
  these wedges above the floor;
* `thm813_onePhaseSofa_eq`: `S_θ = K_θ ∖ N(K_θ)` for every `θ ∈ (0, π/2)`;
* `thm813_WI`: the cap `K_θ` satisfies (WI) for every `θ ∈ (0, π/2)` (the first sentence's
  "its cap satisfies (WI)");
* `thm813_niche_subset`: `N(K_θ) ⊆ K_θ` for every `θ ∈ (0, π/2)` (the paper: "by Lemmas 8.5.3
  and 8.5.4 the whole path belongs to `K_θ` at every acute angle", then Proposition 5.5.4);
* `thm813_reentry`: for `φ* < θ < π/2` the end `q(θ)` of the corner path lies in an open wedge
  `W(t)`, `0 < t < θ` (Lemmas 8.5.3 and 8.6.1);
* `thm813_second`: **the second sentence**: for `φ* < θ < π/2`, `N(K_θ) ⊆ K_θ` and
  `A(K_θ) = |K_θ| − |N(K_θ)| < A₁(θ)`.

**Scope.** `K_θ` is the explicit set `OnePhase.cap θ`, as for the first sentence. That it is a
θ-cap in the sense of `Acute.IsCapθ` (Proposition 8.4.1) is not used here; `Ch08_T813Cap.lean`
shows `OnePhase.cap θ` is the translate by `(τ, 0)` of the Proposition 8.4.1 cap and restates the
theorem for that cap (`t813cap_first`, `t813cap_second`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {θ : ℝ}

/-! ## The support function, the wedges and the niche of `K_θ` -/

theorem thm813_inner_al (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (Acute.al θ t)⟫ = p 0 * sin (θ - t) + p 1 * cos (θ - t) := by
  simp [inner_eq]

theorem thm813_inner_be (t : ℝ) (p : ℝ²) :
    ⟪p, u (Acute.be t)⟫ = -(p 0 * sin t) + p 1 * cos t := by
  simp [inner_eq]

/-- A support point determines the support function. -/
theorem thm813_supportFn_eq_of_max {S : Set ℝ²} {t : ℝ} {P : ℝ²} (hP : P ∈ S)
    (hub : ∀ p ∈ S, ⟪p, u t⟫ ≤ ⟪P, u t⟫) : supportFn S t = ⟪P, u t⟫ := by
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ hP⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩ (mem_image_of_mem _ hP)

theorem thm813_mem_cap {x y : ℝ} : !₂[x, y] ∈ OnePhase.cap θ ↔ OnePhase.InCap θ x y := by
  simp [OnePhase.cap]

/-- `h_{K_θ}(α(t)) = y(t) · u_α(t)`, attained at `c_α(t)`. -/
theorem thm813_supportFn_al (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (OnePhase.cap θ) (Acute.al θ t) =
      OnePhase.Y1 θ t * sin (θ - t) + OnePhase.Y2 θ t * cos (θ - t) := by
  have hP : !₂[OnePhase.Ca1 θ t, OnePhase.Ca2 θ t] ∈ OnePhase.cap θ :=
    thm813_mem_cap.mpr (OnePhase.inCap_Ca h0 h1 ht)
  have e := OnePhase.aval_Ca_self θ t
  simp only [OnePhase.aval] at e
  rw [thm813_supportFn_eq_of_max hP]
  · simp only [thm813_inner_al]; simp; linarith
  · intro p hp
    have := ((show OnePhase.InCap θ (p 0) (p 1) from hp).2.2 t ht).1
    simp only [OnePhase.aval] at this
    simp only [thm813_inner_al]; simp; linarith

/-- `h_{K_θ}(β(t)) = y(t) · u_β(t)`, attained at `c_β(t)`. -/
theorem thm813_supportFn_be (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (OnePhase.cap θ) (Acute.be t) =
      -(OnePhase.Y1 θ t * sin t) + OnePhase.Y2 θ t * cos t := by
  have hP : !₂[OnePhase.Cb1 θ t, OnePhase.Cb2 θ t] ∈ OnePhase.cap θ :=
    thm813_mem_cap.mpr (OnePhase.inCap_Cb h0 h1 ht)
  have e := OnePhase.bval_Cb_self θ t
  simp only [OnePhase.bval] at e
  rw [thm813_supportFn_eq_of_max hP]
  · simp only [thm813_inner_be]; simp; linarith
  · intro p hp
    have := ((show OnePhase.InCap θ (p 0) (p 1) from hp).2.2 t ht).2
    simp only [OnePhase.bval] at this
    simp only [thm813_inner_be]; simp; linarith

/-- **The wedges of `K_θ`**: `W_{K_θ}(t)` (Definition 2.4.1) is the open wedge behind the inner
walls of the one-phase hallway at time `t`. -/
theorem thm813_mem_wedgeS (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) (p : ℝ²) :
    p ∈ Acute.wedgeS θ (OnePhase.cap θ) t ↔ OnePhase.InWedge θ t (p 0) (p 1) := by
  simp only [Acute.wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, thm813_supportFn_al h0 h1 ht,
    thm813_supportFn_be h0 h1 ht, thm813_inner_al, thm813_inner_be, OnePhase.InWedge,
    OnePhase.aval, OnePhase.bval]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- **The niche of `K_θ`** (Definition 5.3.5, `ω = θ`): the union of the wedges `W(t)`,
`0 < t < θ`, above the floor. -/
theorem thm813_nicheθ_eq (h0 : 0 < θ) (h1 : θ < π / 2) :
    Acute.nicheθ θ θ (OnePhase.cap θ) =
      {p | 0 ≤ p 1 ∧ ∃ t ∈ Ioo 0 θ, OnePhase.InWedge θ t (p 0) (p 1)} := by
  ext p
  simp only [Acute.nicheθ, Acute.fanθ, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop,
    thm813_inner_al, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  constructor
  · rintro ⟨⟨hy, -⟩, t, ht, hw⟩
    exact ⟨hy, t, ht, (thm813_mem_wedgeS h0 h1 (Ioo_subset_Icc_self ht) p).mp hw⟩
  · rintro ⟨hy, t, ht, hw⟩
    exact ⟨⟨hy, hy⟩, t, ht, (thm813_mem_wedgeS h0 h1 (Ioo_subset_Icc_self ht) p).mpr hw⟩

/-- **The corner path of `K_θ`**: `q_{K_θ}(t) = q(t)` for `t ∈ [0, θ]`. -/
theorem thm813_innerC (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Acute.innerC θ (OnePhase.cap θ) t = !₂[OnePhase.Q1 θ t, OnePhase.Q2 θ t] := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hY : Acute.outerC θ (OnePhase.cap θ) t = !₂[OnePhase.Y1 θ t, OnePhase.Y2 θ t] := by
    rw [Acute.outerC_eq_cornerAt, thm813_supportFn_al h0 h1 ht, thm813_supportFn_be h0 h1 ht]
    have e1 : OnePhase.Y1 θ t * sin (θ - t) + OnePhase.Y2 θ t * cos (θ - t) =
        ⟪!₂[OnePhase.Y1 θ t, OnePhase.Y2 θ t], u (Acute.al θ t)⟫ := by
      rw [thm813_inner_al]; simp
    have e2 : -(OnePhase.Y1 θ t * sin t) + OnePhase.Y2 θ t * cos t =
        ⟪!₂[OnePhase.Y1 θ t, OnePhase.Y2 θ t], u (Acute.be t)⟫ := by
      rw [thm813_inner_be]; simp
    rw [e1, e2, Acute.cornerAt_inner hs.ne']
  have htan := tan_half_eq hs.ne'
  have hsq := sin_sq_add_cos_sq θ
  have h1c : (1 + cos θ) ≠ 0 := by linarith
  rw [Acute.innerC, hY]
  ext i
  fin_cases i
  · simp only [Acute.wθ, OnePhase.Q1, htan]
    simp [sin_sub]
    field_simp
    linear_combination cos t * hsq
  · simp only [Acute.wθ, OnePhase.Q2, htan]
    simp [cos_sub]
    field_simp
    linear_combination (sin t) * hsq

/-- **(WI) for `K_θ`** (Theorem 8.1.3, first sentence, "its cap satisfies (WI)"), for every
`θ ∈ (0, π/2)`: the inner corner moves weakly to the left. -/
theorem thm813_WI (h0 : 0 < θ) (h1 : θ < π / 2) : Acute.WIθ θ θ (OnePhase.cap θ) := by
  intro a ha b hb hab
  simp only [thm813_innerC h0 h1 ha, thm813_innerC h0 h1 hb]
  simp only [Matrix.cons_val_zero]
  exact (OnePhase.Q1_strictAntiOn h0 h1).antitoneOn ha hb hab

/-- `S_θ = K_θ ∖ N(K_θ)` for every `θ ∈ (0, π/2)`. -/
theorem thm813_onePhaseSofa_eq (h0 : 0 < θ) (h1 : θ < π / 2) :
    onePhaseSofa θ = OnePhase.cap θ \ Acute.nicheθ θ θ (OnePhase.cap θ) := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  ext p
  rw [OnePhase.mem_onePhaseSofa_iff h0 hs.ne' hc.ne', Set.mem_sdiff, thm813_nicheθ_eq h0 h1]
  simp only [OnePhase.cap, mem_ofPred_eq, not_and, not_exists]
  constructor
  · rintro ⟨hK, hw⟩
    exact ⟨hK, fun _ t ht => hw t (Ioo_subset_Icc_self ht)⟩
  · rintro ⟨hK, hw⟩
    refine ⟨hK, fun t ht hwt => ?_⟩
    rcases eq_or_lt_of_le ht.1 with e | e
    · subst e
      have := hwt.2
      simp only [OnePhase.bval, OnePhase.Y2_zero hc.ne', sin_zero, cos_zero, mul_zero,
        mul_one, neg_zero, zero_add] at this
      linarith [hK.1]
    rcases eq_or_lt_of_le ht.2 with e' | e'
    · subst e'
      have := hwt.1
      simp only [OnePhase.aval, OnePhase.Y2_self hc.ne', sub_self, sin_zero, cos_zero,
        mul_zero, mul_one, zero_add] at this
      linarith [hK.1]
    exact hw hK.1 t ⟨e, e'⟩ hwt

/-! ## `K_θ` contains its niche (every acute angle) -/

theorem thm813_aval_zero (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (x y : ℝ) :
    OnePhase.aval θ 0 x y = x * sin θ + y * cos θ - 1 := by
  rw [OnePhase.aval, OnePhase.Y1_zero hs hc, OnePhase.Y2_zero hc, sub_zero]
  linear_combination -(tan_half_mul_sin_add_cos hs)

/-- A floor point on or behind the inner `α`-wall at a time `t ∈ (0, θ)` lies to the left of
`c_α(t)`, hence of the right end `V_R = c_α(0) = (1/s, 0)` of the cap (Lemma 5.5.1, "Wedge
ends"). -/
theorem thm813_floor_le (h0 : 0 < θ) (h1 : θ < π / 2) {t r : ℝ} (ht : t ∈ Ioo 0 θ)
    (hr : OnePhase.aval θ t r 0 ≤ -1) : r ≤ 1 / sin θ := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hCa := OnePhase.inCap_Ca h0 h1 (Ioo_subset_Icc_self ht)
  have hx : OnePhase.Ca1 θ t ≤ 1 / sin θ := by
    have := (hCa.2.2 0 ⟨le_rfl, h0.le⟩).1
    rw [thm813_aval_zero hs.ne' hc.ne'] at this
    rw [le_div_iff₀ hs]
    nlinarith [hCa.1, hc.le]
  have e := OnePhase.aval_sub θ t r 0 (OnePhase.Ca1 θ t) (OnePhase.Ca2 θ t)
  rw [OnePhase.aval_Ca_self] at e
  have hsg : 0 < sin (θ - t) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
  have hcg : 0 ≤ cos (θ - t) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩
  have hcg1 : cos (θ - t) ≤ 1 := cos_le_one _
  have : (r - OnePhase.Ca1 θ t) * sin (θ - t) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hCa.2.1 hcg, hCa.1]
  have : r - OnePhase.Ca1 θ t ≤ 0 := by
    by_contra hc'
    have := mul_pos (lt_of_not_ge hc') hsg
    linarith
  linarith

/-- The reflected bound: a floor point on or behind the inner `β`-wall at a time `t ∈ (0, θ)`
lies to the right of the left end `V_L = (2m − 1/s, 0)` of the cap. -/
theorem thm813_floor_ge (h0 : 0 < θ) (h1 : θ < π / 2) {t r : ℝ} (ht : t ∈ Ioo 0 θ)
    (hr : OnePhase.bval θ t r 0 ≤ -1) : 2 * OnePhase.m θ - 1 / sin θ ≤ r := by
  rw [OnePhase.bval_eq_aval] at hr
  have := thm813_floor_le h0 h1 (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hr
  linarith

/-- The floor segment `[V_L, V_R]` lies in `K_θ`. -/
theorem thm813_floor_inCap (h0 : 0 < θ) (h1 : θ < π / 2) {r : ℝ}
    (hl : 2 * OnePhase.m θ - 1 / sin θ ≤ r) (hr : r ≤ 1 / sin θ) : OnePhase.InCap θ r 0 := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hm := OnePhase.m_neg h0 h1
  have hA := OnePhase.inCap_Ca h0 h1 (u := 0) ⟨le_rfl, h0.le⟩
  have hB := OnePhase.inCap_Cb h0 h1 (u := θ) ⟨h0.le, le_rfl⟩
  rw [OnePhase.Ca1_zero, OnePhase.Ca2_zero hs.ne'] at hA
  rw [OnePhase.Cb1_eq, sub_self, OnePhase.Ca1_zero, OnePhase.Cb2_self hs.ne'] at hB
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / sin θ - (2 * OnePhase.m θ - 1 / sin θ) := ⟨_, rfl⟩
  have hpos : 0 < d := by
    have : 0 < 1 / sin θ := by positivity
    rw [hd]; linarith
  have := OnePhase.inCap_combo (a := (r - (2 * OnePhase.m θ - 1 / sin θ)) / d)
    (b := (1 / sin θ - r) / d) (div_nonneg (by linarith) hpos.le)
    (div_nonneg (by linarith) hpos.le)
    (by rw [← add_div, div_eq_one_iff_eq hpos.ne', hd]; ring) hA hB
  convert this using 1
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hpos.ne', hd]
    ring
  · ring

/-- Every point of `W(t)`, `0 < t < θ`, lies strictly below `q(t)`. -/
theorem thm813_lt_Q2 (h0 : 0 < θ) (h1 : θ < π / 2) {t x y : ℝ} (ht : t ∈ Ioo 0 θ)
    (hw : OnePhase.InWedge θ t x y) : y < OnePhase.Q2 θ t := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  obtain ⟨ha, hb⟩ := hw
  have e1 := OnePhase.aval_sub θ t x y (OnePhase.Q1 θ t) (OnePhase.Q2 θ t)
  have e2 := OnePhase.bval_sub θ t x y (OnePhase.Q1 θ t) (OnePhase.Q2 θ t)
  rw [OnePhase.aval_Q_self hs.ne'] at e1
  rw [OnePhase.bval_Q_self] at e2
  have h1t : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have h2t : 0 < sin (θ - t) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
  have e : (y - OnePhase.Q2 θ t) * sin θ =
      sin t * ((x - OnePhase.Q1 θ t) * sin (θ - t) + (y - OnePhase.Q2 θ t) * cos (θ - t)) +
      sin (θ - t) * (-((x - OnePhase.Q1 θ t) * sin t) + (y - OnePhase.Q2 θ t) * cos t) := by
    have : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
      rw [← sin_add]; ring_nf
    rw [this]; ring
  have hneg : (y - OnePhase.Q2 θ t) * sin θ < 0 := by
    rw [e]
    have hA : (x - OnePhase.Q1 θ t) * sin (θ - t) + (y - OnePhase.Q2 θ t) * cos (θ - t) < 0 := by
      linarith
    have hB : -((x - OnePhase.Q1 θ t) * sin t) + (y - OnePhase.Q2 θ t) * cos t < 0 := by
      linarith
    nlinarith [mul_neg_of_pos_of_neg h1t hA, mul_neg_of_pos_of_neg h2t hB]
  by_contra hc
  nlinarith

/-- **`K_θ` contains its niche** for every `θ ∈ (0, π/2)`: each wedge `W(t)`, `0 < t < θ`, meets
the closed upper half-plane inside the triangle with apex `q(t) ∈ K_θ` (Lemma 8.5.4) and base
on the floor segment `[V_L, V_R]` (Lemma 5.5.3, "Niche inside the cap"). -/
theorem thm813_niche_subset (h0 : 0 < θ) (h1 : θ < π / 2) :
    Acute.nicheθ θ θ (OnePhase.cap θ) ⊆ OnePhase.cap θ := by
  rw [thm813_nicheθ_eq h0 h1]
  rintro p ⟨hy0, t, ht, hw⟩
  show OnePhase.InCap θ (p 0) (p 1)
  set x := p 0
  set y := p 1
  set a := OnePhase.Q1 θ t
  set b := OnePhase.Q2 θ t
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hyb : y < b := thm813_lt_Q2 h0 h1 ht hw
  have hb : 0 < b := hy0.trans_lt hyb
  -- the floor point on the ray from `q(t)` through `p`
  have hby : b - y ≠ 0 := (sub_pos.mpr hyb).ne'
  obtain ⟨lam, hlamd⟩ : ∃ lam, lam = b / (b - y) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamd]; exact div_pos hb (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = a + lam * (x - a) := ⟨_, rfl⟩
  have hlam' : lam * (y - b) = -b := by
    rw [hlamd, div_mul_eq_mul_div, div_eq_iff hby]; ring
  have ha := OnePhase.aval_sub θ t x y a b
  have hb' := OnePhase.bval_sub θ t x y a b
  have har := OnePhase.aval_sub θ t r 0 a b
  have hbr := OnePhase.bval_sub θ t r 0 a b
  rw [OnePhase.aval_Q_self hs.ne'] at ha har
  rw [OnePhase.bval_Q_self] at hb' hbr
  have hra : OnePhase.aval θ t r 0 + 1 = lam * (OnePhase.aval θ t x y + 1) := by
    linear_combination har - lam * ha - cos (θ - t) * hlam' + sin (θ - t) * hr
  have hrb : OnePhase.bval θ t r 0 + 1 = lam * (OnePhase.bval θ t x y + 1) := by
    linear_combination hbr - lam * hb' - cos t * hlam' - sin t * hr
  have hra' : OnePhase.aval θ t r 0 ≤ -1 := by
    have := mul_neg_of_pos_of_neg hlam (by linarith [hw.1] : OnePhase.aval θ t x y + 1 < 0)
    linarith
  have hrb' : OnePhase.bval θ t r 0 ≤ -1 := by
    have := mul_neg_of_pos_of_neg hlam (by linarith [hw.2] : OnePhase.bval θ t x y + 1 < 0)
    linarith
  have hfloor := thm813_floor_inCap h0 h1 (thm813_floor_ge h0 h1 ht hrb')
    (thm813_floor_le h0 h1 ht hra')
  have hq := OnePhase.inCap_Q h0 h1 (Ioo_subset_Icc_self ht)
  have := OnePhase.inCap_combo (a := y / b) (b := (b - y) / b) (div_nonneg hy0 hb.le)
    (div_nonneg (by linarith) hb.le) (by field_simp; ring) hq hfloor
  convert this using 1
  · rw [hr, hlamd]; field_simp; ring
  · field_simp; simp only [mul_zero, add_zero]; rfl

/-! ## For `θ > φ*` the end of the corner path re-enters a wedge -/

/-- For `φ* < θ < π/2`, `E = e^{θ cot θ} < 1 + 2c − c²` (Lemma 8.6.1). -/
theorem thm813_exp_lt (hφ : φStar < θ) (h1 : θ < π / 2) :
    exp (cos θ / sin θ * θ) < 1 + 2 * cos θ - cos θ ^ 2 := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  have hpos : 0 < 1 + 2 * cos θ - cos θ ^ 2 := by nlinarith
  have hz := zeta_neg_of_gt θ hφ h1
  rw [mul_comm]
  exact (lt_log_iff_exp_lt hpos).mp (by linarith)

/-- **Re-entry** (Lemma 8.5.3 with Lemma 8.6.1, as used in the proof of Theorem 8.1.3): for
`φ* < θ < π/2` there is `t ∈ (0, θ)` such that the end `q(θ) = (2m, 0)` of the corner path lies in
the open wedge `W(t)`. -/
theorem thm813_reentry (hφ : φStar < θ) (h1 : θ < π / 2) :
    ∃ t ∈ Ioo 0 θ, OnePhase.InWedge θ t (2 * OnePhase.m θ) 0 := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hm := OnePhase.m_neg h0 h1
  -- `H'(0) < 0`
  have hneg : OnePhase.H' θ 0 < 0 := by
    have e : OnePhase.H' θ 0 =
        (exp (cos θ / sin θ * θ) - (1 + 2 * cos θ - cos θ ^ 2)) / (cos θ * sin θ) := by
      simp only [OnePhase.H', OnePhase.B, mul_zero, exp_zero, sin_zero, cos_zero, mul_one,
        add_zero]
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos (by linarith [thm813_exp_lt hφ h1]) (by positivity)
  -- `H < 0` just after `0`, so `q(θ)` is beyond the inner `β`-wall
  have hH : ∀ᶠ t in 𝓝[>] (0 : ℝ), OnePhase.H θ t < 0 := by
    have hsl := hasDerivAt_iff_tendsto_slope.mp (OnePhase.hasDerivAt_H θ 0)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (OnePhase.H θ) 0 t < 0 :=
      (hsl.mono_left (nhdsWithin_mono _ fun t (ht : t ∈ Ioi (0 : ℝ)) => ht.ne')).eventually
        (gt_mem_nhds hneg)
    filter_upwards [h2, self_mem_nhdsWithin] with t hst ht
    rw [slope_def_field, OnePhase.H_zero hc.ne', sub_zero, sub_zero] at hst
    by_contra hc'
    exact absurd hst (not_lt.mpr (div_nonneg (not_lt.mp hc') (le_of_lt ht)))
  -- `q(θ)` is beyond the inner `α`-wall near `t = 0`
  have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), OnePhase.aval θ t (2 * OnePhase.m θ) 0 < -1 := by
    have hY1 : Continuous (OnePhase.Y1 θ) := continuous_iff_continuousAt.mpr fun t =>
      (OnePhase.hasDerivAt_Y1 hs.ne' hc.ne' t).continuousAt
    have hY2 : Continuous (OnePhase.Y2 θ) := continuous_iff_continuousAt.mpr fun t =>
      (OnePhase.hasDerivAt_Y2 hs.ne' hc.ne' t).continuousAt
    have hcont : Continuous fun t => OnePhase.aval θ t (2 * OnePhase.m θ) 0 := by
      unfold OnePhase.aval; fun_prop
    have hval : OnePhase.aval θ 0 (2 * OnePhase.m θ) 0 < -1 := by
      rw [thm813_aval_zero hs.ne' hc.ne']
      nlinarith
    exact ((hcont.tendsto 0).eventually (gt_mem_nhds hval)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hHt, hAt⟩, hIt⟩ := ((hH.and hA).and (Ioo_mem_nhdsGT h0)).exists
  have e := OnePhase.H_eq hs.ne' hc.ne' t
  rw [OnePhase.Q1_self hs.ne' hc.ne', OnePhase.Q2_self hs.ne' hc.ne'] at e
  exact ⟨t, hIt, hAt, by linarith⟩

/-- A box to the left of `q(θ)` above the floor lies in `N(K_θ)` (the paper: "an open wedge
contains a neighborhood of the left endpoint of the graph"). -/
theorem thm813_box (hφ : φStar < θ) (h1 : θ < π / 2) :
    ∃ δ > 0, ∀ x ∈ Ioo (2 * OnePhase.m θ - δ) (2 * OnePhase.m θ), ∀ y ∈ Ico (0 : ℝ) δ,
      !₂[x, y] ∈ Acute.nicheθ θ θ (OnePhase.cap θ) := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  obtain ⟨t, ht, hA, hB⟩ := thm813_reentry hφ h1
  set A0 := OnePhase.aval θ t (2 * OnePhase.m θ) 0
  set B0 := OnePhase.bval θ t (2 * OnePhase.m θ) 0
  refine ⟨min ((-1 - A0) / 2) ((-1 - B0) / 4), lt_min (by linarith) (by linarith), ?_⟩
  intro x hx y hy
  have hd1 := min_le_left ((-1 - A0) / 2) ((-1 - B0) / 4)
  have hd2 := min_le_right ((-1 - A0) / 2) ((-1 - B0) / 4)
  set δ := min ((-1 - A0) / 2) ((-1 - B0) / 4)
  rw [thm813_nicheθ_eq h0 h1]
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine ⟨hy.1, t, ht, ?_, ?_⟩
  · have e := OnePhase.aval_sub θ t x y (2 * OnePhase.m θ) 0
    have hsg : 0 ≤ sin (θ - t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
    have hcg : cos (θ - t) ≤ 1 := cos_le_one _
    have : (x - 2 * OnePhase.m θ) * sin (θ - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hsg
    have : (y - 0) * cos (θ - t) ≤ y := by
      have hcg0 : 0 ≤ cos (θ - t) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩
      nlinarith [hy.1]
    linarith [hy.2]
  · have e := OnePhase.bval_sub θ t x y (2 * OnePhase.m θ) 0
    have hst : sin t ≤ 1 := sin_le_one _
    have hst0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, pi_pos])
    have hct : cos t ≤ 1 := cos_le_one _
    have hct0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
    have : -((x - 2 * OnePhase.m θ) * sin t) ≤ 2 * OnePhase.m θ - x := by
      nlinarith [hx.2]
    have : (y - 0) * cos t ≤ y := by nlinarith [hy.1]
    linarith [hx.1, hy.2]

/-! ## The identity `|K_θ| − J(q) = A₁(θ)` at every acute angle -/

/-- `|K_θ| − J(q) = A₁(θ)` for every `θ ∈ (0, π/2)`, in the form of Cavalieri's principle
(the computation of `OnePhase.volume_onePhaseSofa`, which needs no bound on `θ` besides
`θ < π/2`). -/
theorem thm813_identity (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∫ y in Icc (0 : ℝ) 1, (OnePhase.Rk θ y - OnePhase.Lk θ y)) -
      ∫ x in Icc (2 * OnePhase.m θ) 0, OnePhase.Yq θ x = A₁ θ := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  obtain ⟨hR, eR⟩ := OnePhase.integral_Rk h0 h1
  obtain ⟨hL, eL⟩ := OnePhase.integral_Lk h0 h1
  obtain ⟨-, eY⟩ := OnePhase.integral_Yq h0 h1
  rw [integral_sub hR hL, eR, eL, eY, ← OnePhase.integral_integrand h0 h1,
    intervalIntegral.integral_of_le h0.le, ← integral_Icc_eq_integral_Ioc]
  have hcont : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Icc 0 θ) :=
    fun g hg => hg.continuousOn.integrableOn_Icc
  have := OnePhase.continuous_F θ; have := OnePhase.continuous_G θ
  have := OnePhase.continuous_Ca1 hs.ne' hc.ne'
  have := OnePhase.continuous_Cb1 hs.ne' hc.ne'; have := OnePhase.continuous_Q2 hs.ne' hc.ne'
  rw [← integral_sub (hcont _ (by fun_prop)) (hcont _ (by fun_prop)),
    ← integral_sub (by exact (hcont _ (by fun_prop)).sub (hcont _ (by fun_prop)))
      (hcont _ (by fun_prop))]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hF := OnePhase.F_pos h0 h1 (t := u) hu.1
  have hG := OnePhase.G_pos h0 h1 (t := u) hu.2
  have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_pos])
  have hsu' : 0 ≤ sin (θ - u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1, pi_pos])
  have hcu : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
  have hcu' : 0 ≤ cos (θ - u) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hu.2, pi_pos], by linarith [hu.1]⟩
  simp only [OnePhase.integrand]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hG.le hsu') hs.le), neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg hF.le hsu) hs.le), neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg hG.le hcu') (mul_nonneg hF.le hcu)) hs.le)]

/-! ## Theorem 8.1.3, second sentence -/

theorem thm813_measurableSet_niche (θ : ℝ) :
    MeasurableSet (Acute.nicheθ θ θ (OnePhase.cap θ)) := by
  unfold Acute.nicheθ Acute.fanθ
  refine MeasurableSet.inter ?_ ?_
  · have m1 : MeasurableSet {p : ℝ² | (0 : ℝ) ≤ p 1} :=
      measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 1).measurable
    have m2 : MeasurableSet {p : ℝ² | (0 : ℝ) ≤ ⟪p, u (Acute.al θ θ)⟫} :=
      measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
    exact m1.inter m2
  · refine (isOpen_biUnion fun t _ => ?_).measurableSet
    simp only [Acute.wedgeS, hpLt]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

/-- **The niche is larger than the region below the corner path**: for `φ* < θ < π/2` there is
`δ > 0` with `|N(K_θ)| ≥ J(q) + δ²`. -/
theorem thm813_volume_niche_ge (hφ : φStar < θ) (h1 : θ < π / 2) :
    ∃ δ > 0, ENNReal.ofReal ((∫ x in Icc (2 * OnePhase.m θ) 0, OnePhase.Yq θ x) + δ * δ) ≤
      volume (Acute.nicheθ θ θ (OnePhase.cap θ)) := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  obtain ⟨δ, hδ, hbox⟩ := thm813_box hφ h1
  obtain ⟨hY, -⟩ := OnePhase.integral_Yq h0 h1
  refine ⟨δ, hδ, ?_⟩
  -- the region below the corner path lies in the niche
  have hD : ∀ x ∈ Icc (2 * OnePhase.m θ) 0, ∀ y ∈ Ico (0 : ℝ) (OnePhase.Yq θ x),
      !₂[x, y] ∈ Acute.nicheθ θ θ (OnePhase.cap θ) := by
    intro x hx y hy
    obtain ⟨ht, hq⟩ := OnePhase.σq_spec h0 h1 hx
    set t := OnePhase.σq θ x
    have hyQ : y < OnePhase.Q2 θ t := hy.2
    have ht' : t ∈ Ioo 0 θ := by
      refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
      · rw [← e, OnePhase.Q2_zero hc.ne'] at hyQ; linarith [hy.1]
      · rw [e, OnePhase.Q2_self hs.ne' hc.ne'] at hyQ; linarith [hy.1]
    rw [thm813_nicheθ_eq h0 h1]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨hy.1, t, ht', ?_⟩
    have := OnePhase.inWedge_below h0 h1 ht hyQ
    rwa [hq] at this
  have hm := OnePhase.m_neg h0 h1
  rw [OnePhase.volume_eq_lintegral_vert (thm813_measurableSet_niche θ)]
  have hle : ∀ x, (Icc (2 * OnePhase.m θ) 0).indicator (fun x => ENNReal.ofReal (OnePhase.Yq θ x)) x +
      (Ioo (2 * OnePhase.m θ - δ) (2 * OnePhase.m θ)).indicator (fun _ => ENNReal.ofReal δ) x ≤
      volume {y : ℝ | !₂[x, y] ∈ Acute.nicheθ θ θ (OnePhase.cap θ)} := by
    intro x
    by_cases hx : x ∈ Icc (2 * OnePhase.m θ) 0
    · have hx' : x ∉ Ioo (2 * OnePhase.m θ - δ) (2 * OnePhase.m θ) := fun h => by
        linarith [h.2, hx.1]
      rw [indicator_of_mem hx, indicator_of_notMem hx', add_zero]
      calc ENNReal.ofReal (OnePhase.Yq θ x) = volume (Ico (0 : ℝ) (OnePhase.Yq θ x)) := by
            rw [Real.volume_Ico, sub_zero]
        _ ≤ _ := measure_mono fun y hy => hD x hx y hy
    · rw [indicator_of_notMem hx, zero_add]
      by_cases hx' : x ∈ Ioo (2 * OnePhase.m θ - δ) (2 * OnePhase.m θ)
      · rw [indicator_of_mem hx']
        calc ENNReal.ofReal δ = volume (Ico (0 : ℝ) δ) := by rw [Real.volume_Ico, sub_zero]
          _ ≤ _ := measure_mono fun y hy => hbox x hx' y hy
      · rw [indicator_of_notMem hx']; exact zero_le
  refine le_trans ?_ (lintegral_mono hle)
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioo),
    lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioo,
    setLIntegral_const, Real.volume_Ioo, sub_sub_cancel,
    ← ofReal_integral_eq_lintegral_ofReal hY
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun x hx =>
          OnePhase.Q2_nonneg h0 h1 (OnePhase.σq_spec h0 h1 hx).1)),
    ← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_add (OnePhase.integral_Yq_nonneg h0 h1) (mul_nonneg hδ.le hδ.le)]

/-- **Theorem 8.1.3, second sentence.** For `φ* < θ < π/2`, `K_θ` still contains its niche,
but the inner walls cut away additional area beyond the corner path:
`N(K_θ) ⊆ K_θ` and `A(K_θ) = |K_θ| − |N(K_θ)| < A₁(θ)`. -/
theorem thm813_second (hφ : φStar < θ) (h1 : θ < π / 2) :
    Acute.nicheθ θ θ (OnePhase.cap θ) ⊆ OnePhase.cap θ ∧
      Acute.areaθ θ θ (OnePhase.cap θ) < A₁ θ := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  have hsub := thm813_niche_subset h0 h1
  refine ⟨hsub, ?_⟩
  obtain ⟨δ, hδ, hge⟩ := thm813_volume_niche_ge hφ h1
  set I := ∫ y in Icc (0 : ℝ) 1, (OnePhase.Rk θ y - OnePhase.Lk θ y)
  set J := ∫ x in Icc (2 * OnePhase.m θ) 0, OnePhase.Yq θ x
  have hJ : 0 ≤ J := OnePhase.integral_Yq_nonneg h0 h1
  have hid := thm813_identity h0 h1
  have hcap : volume (OnePhase.cap θ) = ENNReal.ofReal I := OnePhase.volume_cap h0 h1
  have hcapR : (volume (OnePhase.cap θ)).toReal = max I 0 := by
    rw [hcap, ENNReal.toReal_ofReal']
  have hNle : (volume (Acute.nicheθ θ θ (OnePhase.cap θ))).toReal ≤
      (volume (OnePhase.cap θ)).toReal :=
    ENNReal.toReal_mono (by rw [hcap]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have hNge : J + δ * δ ≤ (volume (Acute.nicheθ θ θ (OnePhase.cap θ))).toReal := by
    have hNtop : volume (Acute.nicheθ θ θ (OnePhase.cap θ)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hcap]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    have := ENNReal.toReal_mono hNtop hge
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hIpos : 0 < I := by
    by_contra hI
    have : max I 0 = 0 := max_eq_right (not_lt.mp hI)
    nlinarith
  rw [Acute.areaθ, hcapR, max_eq_left hIpos.le]
  nlinarith

end AngledSofa.Paper
