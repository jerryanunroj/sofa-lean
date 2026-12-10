import SofaProof.Acute.Eq12PenBasic

/-!
# Penalized selection: pushing one support (Lemmas 6.5.2, 6.5.3 with support information)

For Proposition 12.2.4 we need, besides the area comparison of Lemmas 6.5.2 and 6.5.3
(`exists_isPolyCap_pushθ` in `PolyBalance.lean`), the position of the pushed polygon:

* `isPolyCap_capH_push_floating`: at a floating normal `t ∉ Φ` with `σ_K(t) > 0` the pushed polygon
  `C_Θ(h⁺)` is itself a polygon cap (no translation is needed);
* `exists_push_pinnedθ`: at a pinned normal the pushed polygon, translated back by an explicit
  vector `w` of size `O(ε)`, is a polygon cap;
* `mem_capH_push_of_contract`: contraction of `K` toward a point of the pushed line lands in the
  pushed polygon (proof of Proposition 12.2.4, "Pinned normals");
* `exists_near_of_mem_capH_push`: every point of the pushed polygon lies within `2Rε/r` of `K`,
  where `K` lies in the disc of radius `R` about the origin and contains a disc of radius `r`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-- The constant `c_{θ,ω}` bounding the translation in `exists_push_pinnedθ`:
`2 / sin ε + 1` for `ε = θ − ω > 0`, and `1` at a full turn. -/
def cwθ (θ ω : ℝ) : ℝ := if ω < θ then 2 / sin (θ - ω) + 1 else 1

section Push

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- **Lemmas 6.5.2 and 6.5.3 at a pinned normal, with the translation recorded.** For a polygon
cap `K`, a pinned normal `t ∈ Φ` with `σ_K(t) > 0`, and small `ε > 0`, the pushed polygon
`C_Θ(h⁺)`, `h⁺ = h_K + ε 1_{t}`, translated by `-w` is a polygon cap `K₀` whose area functional
dominates `A_Θ(h⁺)`, where the translation `w` (which restores the two widths, Lemma 5.3.2) has
`|w₁| + |w₂| ≤ c_{θ,ω} ε`. (This is `exists_isPolyCap_pushθ` with `K₀` and `w` made explicit; the
hypothesis `C ∈ K` is automatic at a pinned normal.) -/
theorem exists_push_pinnedθ (hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (htF : t ∈ fanθFin θ ω)
    (hσ : 0 < sigmaHθ θ ω Θ (supportFn K) t) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ w : ℝ², |w 0| + |w 1| ≤ cwθ θ ω * ε ∧
      IsPolyCapθ θ ω Θ (capHθ θ ω Θ (transH (pushH (supportFn K) t ε) (-w))) ∧
      areaHθ θ ω Θ hP.nonempty (pushH (supportFn K) t ε) ≤
        polyAreaθ θ ω Θ (capHθ θ ω Θ (transH (pushH (supportFn K) t ε) (-w))) := by
  have ht : t ∈ diamondθFin θ ω Θ := mem_diamondθFin_of_fan htF
  set h := supportFn K with hh
  have hset := hP.setup
  have hC : ω < θ → topC θ ω ∈ K := fun hlt => topC_mem hset hK.1 hlt
  have hfan1 : ∀ s ∈ fanθFin θ ω, h s = 1 := by
    intro s hs
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs', hh]
    exacts [hK.1.supp_end, hK.1.supp_top]
  -- two distinct fan normals force `ω < θ`
  have hfan2 : ∀ s ∈ fanθFin θ ω, ∀ s' ∈ fanθFin θ ω, s ≠ s' → ω < θ := by
    intro s hs s' hs' hne
    refine lt_of_le_of_ne hset.ω_le fun hωθ => hne ?_
    have : al θ ω = π / 2 := by rw [hωθ]; simp only [al]; ring
    rcases mem_fanθFin.1 hs with rfl | rfl <;> rcases mem_fanθFin.1 hs' with rfl | rfl <;>
      simp [this]
  obtain ⟨δ₀, hδ₀, htop⟩ := exists_top_point_pushθ hP hK ht hσ
  set c : ℝ := if ω < θ then min ⟪cornerR θ K, u (al θ ω)⟫ (cornerL θ ω K 1) else 1 with hc
  have hcpos : 0 < c := by
    rw [hc]
    split_ifs with hlt
    · exact lt_min (inner_cornerR_u_al_pos hset hlt hK.1 (hC hlt))
        (cornerL_one_pos hset hlt hK.1 (hC hlt))
    · exact one_pos
  refine ⟨min δ₀ (min 1 c), lt_min hδ₀ (lt_min one_pos hcpos), fun ε hε => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hεδ₀ : ε ≤ δ₀ := le_of_lt (lt_of_lt_of_le hεlt (min_le_left _ _))
  have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _)))
  have hεc : ε ≤ c := le_of_lt (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _)))
  have hεR : ω < θ → ε ≤ ⟪cornerR θ K, u (al θ ω)⟫ := fun hlt => by
    rw [hc, if_pos hlt] at hεc; exact hεc.trans (min_le_left _ _)
  have hεL : ω < θ → ε ≤ cornerL θ ω K 1 := fun hlt => by
    rw [hc, if_pos hlt] at hεc; exact hεc.trans (min_le_right _ _)
  set hplus := pushH h t ε with hplus_def
  -- (A): the two upper fan lines are touched
  have hA : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s := by
    intro s hs
    by_cases hst : s = t
    · subst hst
      obtain ⟨p, hp, hps⟩ := htop ε ⟨hε0, hεδ₀⟩
      exact ⟨p, hp, by rw [hps, hplus_def, pushH_apply, if_pos rfl]⟩
    · refine ⟨topC θ ω, mem_capH_pushθ hP hK hε0.le (hC (hfan2 s hs t htF hst)) fun htf => ?_, ?_⟩
      · rcases mem_fanθFin.1 htf with ht' | ht' <;> rw [ht']
        · rw [inner_topC_u_al hset]; exact hε1
        · rw [inner_topC_pi_div_two]; exact hε1
      · rw [hplus_def, pushH_apply, if_neg hst, add_zero]
        rw [hfan1 s hs]
        rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
        · exact inner_topC_u_al hset
        · exact inner_topC_pi_div_two θ ω
  -- (B): the two lower fan lines are touched
  have hB : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s - 1 := by
    intro s hs
    by_cases hst : s = t
    · -- the pushed bottom line: take a point of `K` at height `ε` in direction `u_t`
      subst hst
      have hs1 : h s = 1 := hfan1 s hs
      obtain ⟨q₁, hq₁, hq₁s⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty s
      obtain ⟨q₀, hq₀, hq₀s⟩ : ∃ q ∈ K, ⟪q, u s⟫ = 0 := by
        rcases mem_fanθFin.1 hs with hs' | hs'
        · obtain ⟨q, hq, hqs⟩ :=
            exists_supportFn_eq hK.1.isCompact hK.1.nonempty (al θ ω + π)
          refine ⟨q, hq, ?_⟩
          rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_add_pi, hqs, hK.1.supp_end_pi]
        · obtain ⟨q, hq, hqs⟩ :=
            exists_supportFn_eq hK.1.isCompact hK.1.nonempty (3 * π / 2)
          refine ⟨q, hq, ?_⟩
          rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_three_pi_div_two, hqs,
            hK.1.supp_floor]
      set q := (1 - ε) • q₀ + ε • q₁ with hq_def
      have hqK : q ∈ K := hK.1.convex hq₀ hq₁ (by linarith) hε0.le (by ring)
      have hqs : ⟪q, u s⟫ = ε := by
        rw [hq_def, inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₀s, hq₁s,
          ← hh, hs1]
        ring
      refine ⟨q, mem_capH_pushθ hP hK hε0.le hqK fun _ => by rw [hqs], ?_⟩
      rw [hplus_def, pushH_apply, if_pos rfl, hs1, hqs]
      ring
    · -- the other fan line is untouched: use the corresponding corner of `K`
      have hs1 : h s = 1 := hfan1 s hs
      have hlow : ∀ (p : ℝ²), p ∈ K → (t ∈ fanθFin θ ω → ε ≤ ⟪p, u t⟫) →
          ⟪p, u s⟫ = 0 → ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s - 1 := by
        intro p hpK hpt hps
        refine ⟨p, mem_capH_pushθ hP hK hε0.le hpK hpt, ?_⟩
        rw [hplus_def, pushH_apply, if_neg hst, add_zero, hs1, hps]
        ring
      rcases mem_fanθFin.1 hs with hs' | hs'
      · -- `s = α(ω)`: use the left corner `V_L`
        refine hlow (cornerL θ ω K) (hK.1.cornerL_mem hset) (fun htf => ?_) ?_
        · have hlt := hfan2 s hs t htf hst
          have hts : t = π / 2 := by
            rcases mem_fanθFin.1 htf with ht' | ht'
            · exact absurd (hs'.trans ht'.symm) hst
            · exact ht'
          rw [hts, inner_u_pi_div_two]
          exact hεL hlt
        · rw [hs']; exact inner_cornerL_u_al θ ω K
      · -- `s = π/2`: use the right corner `V_R`
        refine hlow (cornerR θ K) (hK.1.cornerR_mem hset) (fun htf => ?_) ?_
        · have hlt := hfan2 s hs t htf hst
          have hts : t = al θ ω := by
            rcases mem_fanθFin.1 htf with ht' | ht'
            · exact ht'
            · exact absurd (hs'.trans ht'.symm) hst
          rw [hts]
          exact hεR hlt
        · rw [hs', inner_u_pi_div_two, cornerR_one]
  -- translate so that the two widths are again `1`
  set a := hplus (al θ ω) - 1 with ha
  set b := hplus (π / 2) - 1 with hb
  set w : ℝ² := if ω < θ then !₂[(a - b * cos (θ - ω)) / sin (θ - ω), b] else !₂[0, b] with hw
  have hw1 : ⟪w, u (al θ ω)⟫ = a := by
    rw [inner_u_al, hw]
    split_ifs with hlt
    · have hsε : 0 < sin (θ - ω) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hset.θ_lt_pi, hset.ω_pos])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · have hωθ : ω = θ := le_antisymm hset.ω_le (not_lt.1 hlt)
      have hal : al θ ω = π / 2 := by rw [hωθ]; simp only [al]; ring
      rw [show θ - ω = 0 by linarith]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sin_zero,
        cos_zero]
      rw [ha, hb, hal]
      ring
  have hw2 : ⟪w, u (π / 2)⟫ = b := by
    rw [inner_u_pi_div_two, hw]
    split_ifs <;> simp
  -- the size of the translation
  have hεpos : 0 ≤ ε := hε0.le
  have hia : ∀ s ∈ fanθFin θ ω, |hplus s - 1| ≤ ε := by
    intro s hs
    rw [hplus_def, pushH_apply, hfan1 s hs]
    split_ifs <;> simp [abs_of_nonneg hεpos, hεpos]
  have haε : |a| ≤ ε := hia _ (al_mem_fanθFin θ ω)
  have hbε : |b| ≤ ε := hia _ (pi_div_two_mem_fanθFin θ ω)
  have hwbound : |w 0| + |w 1| ≤ cwθ θ ω * ε := by
    rw [hw, cwθ]
    split_ifs with hlt
    · have hsε : 0 < sin (θ - ω) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hset.θ_lt_pi, hset.ω_pos])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
]
      have hc := abs_cos_le_one (θ - ω)
      have h1 : |a - b * cos (θ - ω)| ≤ 2 * ε := by
        calc |a - b * cos (θ - ω)| ≤ |a| + |b| * |cos (θ - ω)| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ ε + ε * 1 := by gcongr
          _ = 2 * ε := by ring
      rw [abs_div, abs_of_pos hsε]
      have h2 : |a - b * cos (θ - ω)| / sin (θ - ω) ≤ 2 * ε / sin (θ - ω) :=
        div_le_div_of_nonneg_right h1 hsε.le
      have h3 : 2 * ε / sin (θ - ω) = 2 / sin (θ - ω) * ε := by ring
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_zero, zero_add]
      linarith
  set h₀ := transH hplus (-w) with h₀_def
  have h₀_apply : ∀ s, h₀ s = hplus s - ⟪w, u s⟫ := by
    intro s
    rw [h₀_def, transH, inner_neg_left]
    ring
  have h₀ω : h₀ (al θ ω) = 1 := by rw [h₀_apply, hw1, ha]; ring
  have h₀π : h₀ (π / 2) = 1 := by rw [h₀_apply, hw2, hb]; ring
  have hmemiff : ∀ q : ℝ², q - w ∈ capHθ θ ω Θ h₀ ↔ q ∈ capHθ θ ω Θ hplus := by
    intro q
    rw [h₀_def, capH_transHθ hP, mem_preimage, sub_neg_eq_add, sub_add_cancel]
  have hA₀ : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h₀, ⟪p, u s⟫ = h₀ s := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hA s hs
    exact ⟨q - w, (hmemiff q).2 hq, by rw [inner_sub_left, hqs, h₀_apply]⟩
  have hB₀ : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h₀, ⟪p, u s⟫ = h₀ s - 1 := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hB s hs
    exact ⟨q - w, (hmemiff q).2 hq, by rw [inner_sub_left, hqs, h₀_apply]; ring⟩
  have hpoly : IsPolyCapθ θ ω Θ (capHθ θ ω Θ h₀) := isPolyCap_capHθ hP h₀ω h₀π hA₀ hB₀
  refine ⟨w, hwbound, hpoly, ?_⟩
  rw [polyAreaθ_eq_areaHθ hP hpoly.1]
  calc areaHθ θ ω Θ hP.nonempty hplus = areaHθ θ ω Θ hP.nonempty h₀ := by
        rw [h₀_def, areaH_transHθ hP]
    _ ≤ areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ h₀)) :=
        areaH_le_areaH_supportFnθ hP h₀ω h₀π hpoly


/-- At a floating normal, `K` lies in the pushed polygon. -/
lemma subset_capH_push_floating (hK : IsPolyCapθ θ ω Θ K) {t ε : ℝ} (hε : 0 ≤ ε)
    (htF : t ∉ fanθFin θ ω) : K ⊆ capHθ θ ω Θ (pushH (supportFn K) t ε) :=
  fun _ hp => mem_capH_pushθ hP hK hε hp fun h => absurd h htF

/-- **Lemma 6.5.3 at a floating normal**: pushing a floating support out by `ε ≥ 0` gives a
polygon cap `C_Θ(h⁺)` (no translation is needed, since the four fan lines are unchanged). -/
theorem isPolyCap_capH_push_floating (hK : IsPolyCapθ θ ω Θ K) {t ε : ℝ} (hε : 0 ≤ ε)
    (htF : t ∉ fanθFin θ ω) :
    IsPolyCapθ θ ω Θ (capHθ θ ω Θ (pushH (supportFn K) t ε)) := by
  have hsub := subset_capH_push_floating hP hK hε htF
  have hne : ∀ s ∈ fanθFin θ ω, s ≠ t := fun s hs h => htF (h ▸ hs)
  have hval : ∀ s ∈ fanθFin θ ω, pushH (supportFn K) t ε s = supportFn K s := by
    intro s hs; rw [pushH_apply, if_neg (hne s hs), add_zero]
  refine isPolyCap_capHθ hP ?_ ?_ (fun s hs => ?_) (fun s hs => ?_)
  · rw [hval _ (al_mem_fanθFin θ ω)]; exact hK.1.supp_end
  · rw [hval _ (pi_div_two_mem_fanθFin θ ω)]; exact hK.1.supp_top
  · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty s
    exact ⟨p, hsub hp, by rw [hval s hs, hps]⟩
  · obtain ⟨p, hp, hps⟩ := exists_lower_pointθ hK.1 hs
    exact ⟨p, hsub hp, by rw [hval s hs, hps]⟩

/-- **Contraction toward the pushed line** (proof of Proposition 12.2.4, pinned normals): for
`p ∈ K` on the upper line of a pinned normal `t` and `0 ≤ ε ≤ 1`,
`(1 − ε) K + ε p ⊆ C_Θ(h⁺)`. -/
lemma mem_capH_push_of_contract (hK : IsPolyCapθ θ ω Θ K) {t ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {p x : ℝ²} (hp : p ∈ K) (hpt : t ∈ fanθFin θ ω → ⟪p, u t⟫ = 1)
    (hx : x ∈ K) : (1 - ε) • x + ε • p ∈ capHθ θ ω Θ (pushH (supportFn K) t ε) := by
  refine mem_capH_pushθ hP hK hε0 (hK.1.convex hx hp (by linarith) hε0 (by ring))
    fun htf => ?_
  have hx0 : 0 ≤ ⟪x, u t⟫ := by
    rcases mem_fanθFin.1 htf with rfl | rfl
    · exact (hK.1.subset_fanθ hx).2
    · rw [inner_u_pi_div_two]; exact (hK.1.subset_fanθ hx).1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hpt htf]
  nlinarith

/-- **The pushed polygon stays near `K`**: if `K` lies in the disc of radius `R` about the origin
and contains a disc of radius `r > 0`, then every point of `C_Θ(h⁺)`, `h⁺ = h_K + ε 1_{t}`, lies
within `2Rε/r` of `K` (move it toward the center of the disc by the fraction `ε/(ε + r)`). -/
lemma exists_near_of_mem_capH_push (hK : IsPolyCapθ θ ω Θ K) {t ε R r : ℝ} (hε0 : 0 ≤ ε)
    (hr : 0 < r) {z : ℝ²} (hball : Metric.closedBall z r ⊆ K)
    (hR : K ⊆ Metric.closedBall 0 R) {x : ℝ²}
    (hx : x ∈ capHθ θ ω Θ (pushH (supportFn K) t ε)) :
    ∃ y ∈ K, dist x y ≤ 2 * R * ε / r := by
  set μ := ε / (ε + r) with hμ
  have hεr : 0 < ε + r := by linarith
  have hμ0 : 0 ≤ μ := div_nonneg hε0 hεr.le
  have hμ1 : 1 - μ = r / (ε + r) := by rw [hμ]; field_simp; ring
  have hμ1' : 0 ≤ 1 - μ := by rw [hμ1]; positivity
  have hμr : (1 - μ) * ε = μ * r := by rw [hμ1, hμ]; field_simp
  set y := (1 - μ) • x + μ • z with hy
  have hz : z ∈ K := hball (Metric.mem_closedBall_self hr.le)
  have hKc := hK.1.isCompact
  have hyK : y ∈ K := by
    rw [← capH_supportFnθ hP hK, mem_capH_iffθ hP]
    obtain ⟨hx1, hx2⟩ := (mem_capH_iffθ hP).1 hx
    have hz' : z ∈ capHθ θ ω Θ (supportFn K) := by rw [capH_supportFnθ hP hK]; exact hz
    obtain ⟨hz1, -⟩ := (mem_capH_iffθ hP).1 hz'
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := hx1 s hs
      have h2 := hz1 s hs
      rw [pushH_apply] at h1
      have h3 : supportFn K s - 1 ≤ ⟪x, u s⟫ := by split_ifs at h1 <;> linarith
      rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    · have h1 := hx2 s hs
      have h2 := inner_add_le_supportFn hKc hr.le hball s
      rw [pushH_apply] at h1
      rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      split_ifs at h1
      · nlinarith
      · nlinarith
  refine ⟨y, hyK, ?_⟩
  have hxy : x - y = μ • (x - z) := by rw [hy]; module
  have hyz : y - z = (1 - μ) • (x - z) := by rw [hy]; module
  have hyz' : ‖y - z‖ ≤ 2 * R := by
    have h1 := Metric.mem_closedBall.1 (hR hyK)
    have h2 := Metric.mem_closedBall.1 (hR hz)
    rw [dist_zero_right] at h1 h2
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ1', hμ1] at hyz'
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0, hμ]
  have hxz := norm_nonneg (x - z)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hεr hr]
  rw [div_mul_eq_mul_div, div_le_iff₀ hεr] at hyz'
  nlinarith

end Push

end AngledSofa.Acute
