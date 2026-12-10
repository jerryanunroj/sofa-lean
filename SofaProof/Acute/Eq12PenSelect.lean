import SofaProof.Acute.Eq12PenBasic

/-!
# Penalized selection (Lemma 12.2.3)

* `exists_isPenalMaxθ`: on a fixed mesh `Θ_n` and in a closed disc `B` containing the comparison
  polygon `C_n`, the functional `A_n − P_n` attains its maximum among the polygon caps in `B`
  (proof of Lemma 12.2.3, "Compactness" and "Upper semicontinuity"). The key step is the claim
  of the paper that the end strips and the supporting half-planes of a Hausdorff limit `L` of
  polygon caps at the sampled normals cut out exactly `L` (`capH_supportFn_limit`).
* `tendsto_of_isPenalMaxθ`: every choice of penalized maximizers on the dyadic meshes converges to
  `K*` (proof of Lemma 12.2.3, "Identification").
* `lemma1223 : Lemma1223`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## Limits of polygon caps on a fixed mesh -/

section Limit

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- **The claim in the proof of Lemma 12.2.3** (fixed mesh): if polygon caps `K_j` on `Θ`
converge to a set `L` containing a disc, then the end strips and the supporting half-planes of
`L` at the sampled normals cut out exactly `L`. (Move a point of the cut-out region a positive
fraction of the way toward the center of the disc: it then satisfies every inequality with a
uniform margin, so it lies in every late `K_j`, hence in `L`.) -/
theorem capH_supportFn_limit {Ks : ℕ → Set ℝ²} {L : Set ℝ²}
    (hKs : ∀ j, IsPolyCapθ θ ω Θ (Ks j)) (hLc : IsCompact L) (hLne : L.Nonempty)
    (htend : Tendsto (fun j => Metric.hausdorffDist (Ks j) L) atTop (𝓝 0))
    {z : ℝ²} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall z r ⊆ L) :
    capHθ θ ω Θ (supportFn L) = L := by
  set h' := supportFn L with hh'
  have hconv : ∀ s : ℝ, Tendsto (fun n => supportFn (Ks n) s) atTop (𝓝 (h' s)) := by
    intro s
    have hb : ∀ n, |supportFn (Ks n) s - h' s| ≤ Metric.hausdorffDist (Ks n) L := fun n =>
      abs_supportFn_sub_le_hausdorffDist (hKs n).1.isCompact hLc (hKs n).1.nonempty hLne s
    have := squeeze_zero_norm' (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]; exact hb n) htend
    exact tendsto_sub_nhds_zero_iff.1 this
  have hvals : ∀ s c : ℝ, (∀ n, supportFn (Ks n) s = c) → h' s = c := by
    intro s c hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  have hω' : h' (al θ ω) = 1 := hvals _ _ fun n => (hKs n).1.supp_end
  have hπ' : h' (π / 2) = 1 := hvals _ _ fun n => (hKs n).1.supp_top
  have hωπ' : h' (al θ ω + π) = 0 := hvals _ _ fun n => (hKs n).1.supp_end_pi
  have h3π' : h' (3 * π / 2) = 0 := hvals _ _ fun n => (hKs n).1.supp_floor
  have hfan1 : ∀ s ∈ fanθFin θ ω, h' s = 1 := by
    intro s hs
    rcases mem_fanθFin.1 hs with rfl | rfl
    exacts [hω', hπ']
  -- `L ⊆ capHθ h'`
  have hLsub : L ⊆ capHθ θ ω Θ h' := by
    intro p hp
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s _ => le_supportFn hLc hp s⟩
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
    · rw [hω', sub_self]
      have hb := le_supportFn hLc hp (al θ ω + π)
      rw [← hh', hωπ', u_add_pi, inner_neg_right] at hb
      linarith
    · rw [hπ', sub_self]
      have hb := le_supportFn hLc hp (3 * π / 2)
      rw [← hh', h3π', u_three_pi_div_two, inner_neg_right] at hb
      linarith
  refine Subset.antisymm (fun x hx => ?_) hLsub
  obtain ⟨hx1, hx2⟩ := (mem_capH_iffθ hP).1 hx
  have hz : z ∈ L := hball (Metric.mem_closedBall_self hr.le)
  obtain ⟨hz1, -⟩ := (mem_capH_iffθ hP).1 (hLsub hz)
  -- the moved points lie in `L`
  have hmoved : ∀ μ : ℝ, 0 < μ → μ ≤ 1 → (1 - μ) • x + μ • z ∈ L := by
    intro μ hμ0 hμ1
    set y := (1 - μ) • x + μ • z with hy
    have hev : ∀ᶠ n in atTop, y ∈ Ks n := by
      filter_upwards [htend.eventually (eventually_le_nhds (mul_pos hμ0 hr))] with n hn
      rw [← capH_supportFnθ hP (hKs n), mem_capH_iffθ hP]
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have e : supportFn (Ks n) s = 1 := by
          rcases mem_fanθFin.1 hs with rfl | rfl
          exacts [(hKs n).1.supp_end, (hKs n).1.supp_top]
        have h1 := hx1 s hs
        have h2 := hz1 s hs
        rw [hfan1 s hs] at h1 h2
        rw [e, hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith
      · have h1 := hx2 s hs
        have h2 := inner_add_le_supportFn hLc hr.le hball s
        have h3 := abs_le.1 ((abs_supportFn_sub_le_hausdorffDist (hKs n).1.isCompact hLc
          (hKs n).1.nonempty hLne s).trans hn)
        rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rw [← hh'] at h2 h3
        nlinarith
    have hb : ∀ᶠ n in atTop, Metric.infDist y L ≤ Metric.hausdorffDist (Ks n) L := by
      filter_upwards [hev] with n hn
      exact Metric.infDist_le_hausdorffDist_of_mem hn
        (hausdorffEDist_ne_top_of_isCompact (hKs n).1.isCompact hLc (hKs n).1.nonempty hLne)
    have hz0 : Metric.infDist y L = 0 :=
      le_antisymm (ge_of_tendsto htend hb) Metric.infDist_nonneg
    exact (hLc.isClosed.mem_iff_infDist_zero hLne).2 hz0
  -- let the fraction tend to zero
  have hlim : Tendsto (fun μ : ℝ => (1 - μ) • x + μ • z) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun μ : ℝ => (1 - μ) • x + μ • z := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine hLc.isClosed.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
  exact hmoved μ hμ.1 hμ.2.le

end Limit

/-! ## Existence on a fixed mesh -/

/-- The penalty converges along Hausdorff convergent sequences. -/
theorem tendsto_penaltyθ {n : ℕ} {Kstar L : Set ℝ²} {Ks : ℕ → Set ℝ²}
    (hconv : ∀ s, Tendsto (fun j => supportFn (Ks j) s) atTop (𝓝 (supportFn L s))) :
    Tendsto (fun j => penaltyθ θ ω n Kstar (Ks j)) atTop (𝓝 (penaltyθ θ ω n Kstar L)) := by
  unfold penaltyθ
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ => ?_)
  exact (((hconv _).sub tendsto_const_nhds).pow 2).add (((hconv _).sub tendsto_const_nhds).pow 2)

/-- **Lemma 12.2.3, existence on a fixed mesh.** For a maximizer `K*` and a closed disc
`B = B̄(0, R)` containing the comparison polygon `C_n`, the functional `A_n − P_n` attains its
maximum among the polygon caps in `B` on `Θ_n`, `n ≥ 2`. -/
theorem exists_isPenalMaxθ (hs : Setup θ ω) {Kstar : Set ℝ²} (hmax : IsMaxCapθ θ ω Kstar)
    {n : ℕ} (hn : 1 < n) {R : ℝ}
    (hC : polyCapθ θ ω (uniformAngles ω n) Kstar ⊆ Metric.closedBall 0 R) :
    ∃ K, IsPenalMaxθ θ ω n Kstar (Metric.closedBall 0 R) K := by
  classical
  set Θ := uniformAngles ω n with hΘ
  have hP : PolySetupθ θ ω Θ := ⟨hs, uniformAngles_isAngleSet hs.ω_pos hn⟩
  set B : Set ℝ² := Metric.closedBall 0 R with hBdef
  set F : Set ℝ² → ℝ := fun K => polyAreaθ θ ω Θ K - penaltyθ θ ω n Kstar K with hF
  set Cn := polyCapθ θ ω Θ Kstar with hCn
  have hCpoly : IsPolyCapθ θ ω Θ Cn := isPolyCap_polyCapθ hP hmax.1
  set M := F Cn with hM
  have hMval : M = polyAreaθ θ ω Θ Cn := by
    rw [hM, hF]; simp only; rw [penaltyθ_polyCapθ hP hmax.1, sub_zero]
  have hMq : (1 : ℝ) / 4 ≤ M := by
    rw [hMval, polyAreaθ_polyCapθ hP hmax.1]
    exact (quarter_le_areaθ_of_isMaxCapθ hs hmax).trans (hmax.1.areaθ_le_polyAreaθ hP)
  have hpen0 : ∀ K, 0 ≤ penaltyθ θ ω n Kstar K := fun K => penaltyθ_nonneg hs.ω_pos.le n _ K
  set S : Set ℝ := {v | ∃ K, IsPolyCapθ θ ω Θ K ∧ K ⊆ B ∧ M ≤ F K ∧ F K = v} with hS
  have hSne : S.Nonempty := ⟨M, Cn, hCpoly, hC, le_rfl, rfl⟩
  have hBfin : volume B ≠ ⊤ := (isCompact_closedBall (0 : ℝ²) R).measure_lt_top.ne
  have hFle : ∀ K, IsPolyCapθ θ ω Θ K → K ⊆ B → F K ≤ (volume B).toReal := by
    intro K hK hKB
    have h1 := polyAreaθ_le_volume hP hK
    have h2 : (volume K).toReal ≤ (volume B).toReal := ENNReal.toReal_mono hBfin (measure_mono hKB)
    have := hpen0 K
    simp only [hF]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨(volume B).toReal, fun v hv => ?_⟩
    obtain ⟨K, hK, hKB, -, rfl⟩ := hv
    exact hFle K hK hKB
  set A' := sSup S with hA'
  have hMA : M ≤ A' := le_csSup hbdd ⟨Cn, hCpoly, hC, le_rfl, rfl⟩
  -- a maximizing sequence
  have hseq : ∀ j : ℕ, ∃ K : Set ℝ², IsPolyCapθ θ ω Θ K ∧ K ⊆ B ∧ M ≤ F K ∧
      A' - 1 / (j + 1) < F K := by
    intro j
    have hlt : A' - 1 / (j + 1) < A' := by
      have : (0 : ℝ) < 1 / (j + 1) := by positivity
      linarith
    obtain ⟨v, hvS, hvlt⟩ := exists_lt_of_lt_csSup hSne hlt
    obtain ⟨K, hK, hKB, hMK, rfl⟩ := hvS
    exact ⟨K, hK, hKB, hMK, hvlt⟩
  choose Ks hKs hKB hKM hKlt using hseq
  -- Blaschke selection
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, hLB, hLtend⟩ :=
    exists_tendsto_hausdorffDist (K := Ks) (fun j => (hKs j).1.isCompact)
      (fun j => (hKs j).1.nonempty) (fun j => (hKs j).1.convex) hKB
  have hconv : ∀ s : ℝ, Tendsto (fun j => supportFn (Ks (φ j)) s) atTop (𝓝 (supportFn L s)) := by
    intro s
    have hb : ∀ j, |supportFn (Ks (φ j)) s - supportFn L s| ≤
        Metric.hausdorffDist (Ks (φ j)) L := fun j =>
      abs_supportFn_sub_le_hausdorffDist (hKs (φ j)).1.isCompact hLc (hKs (φ j)).1.nonempty hLne s
    have := squeeze_zero_norm' (Eventually.of_forall fun j => by
      rw [Real.norm_eq_abs]; exact hb j) hLtend
    exact tendsto_sub_nhds_zero_iff.1 this
  -- the limit has positive area, hence contains a disc
  have hq : ∀ j, (1 : ℝ) / 4 ≤ polyAreaθ θ ω Θ (Ks j) := by
    intro j
    have h1 := hKM j
    have h2 := hpen0 (Ks j)
    simp only [hF] at h1
    linarith
  have hvol : ENNReal.ofReal ((1 : ℝ) / 4) ≤ volume L :=
    le_volume_of_tendsto_hausdorffDist (fun j => (hKs (φ j)).1.isCompact)
      (fun j => (hKs (φ j)).1.nonempty) hLc hLne hLtend
      (Eventually.of_forall (fun j =>
        ofReal_le_volume_of_polyAreaθ hP (hKs (φ j)) (hq (φ j)))).frequently
  have hLvol : volume L ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, ENNReal.ofReal_eq_zero] at hvol
    norm_num at hvol
  obtain ⟨z, r, hr, hball⟩ := exists_closedBall_subset hLconv hLvol
  -- `L` is a polygon cap
  have hcapH : capHθ θ ω Θ (supportFn L) = L :=
    capH_supportFn_limit hP (fun j => hKs (φ j)) hLc hLne hLtend hr hball
  have hvals : ∀ s c : ℝ, (∀ j, supportFn (Ks (φ j)) s = c) → supportFn L s = c := by
    intro s c hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  have hω' : supportFn L (al θ ω) = 1 := hvals _ _ fun j => (hKs (φ j)).1.supp_end
  have hπ' : supportFn L (π / 2) = 1 := hvals _ _ fun j => (hKs (φ j)).1.supp_top
  have hωπ' : supportFn L (al θ ω + π) = 0 := hvals _ _ fun j => (hKs (φ j)).1.supp_end_pi
  have h3π' : supportFn L (3 * π / 2) = 0 := hvals _ _ fun j => (hKs (φ j)).1.supp_floor
  have hLpoly : IsPolyCapθ θ ω Θ L := by
    rw [← hcapH]
    refine isPolyCap_capHθ hP hω' hπ' (fun s _ => ?_) (fun s hs => ?_)
    · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne s
      exact ⟨p, by rw [hcapH]; exact hp, hps⟩
    · rcases mem_fanθFin.1 hs with hs' | hs'
      · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne (al θ ω + π)
        rw [hωπ', u_add_pi, inner_neg_right] at hps
        refine ⟨p, by rw [hcapH]; exact hp, ?_⟩
        rw [hs', hω']
        linarith
      · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne (3 * π / 2)
        rw [h3π', u_three_pi_div_two, inner_neg_right] at hps
        refine ⟨p, by rw [hcapH]; exact hp, ?_⟩
        rw [hs', hπ']
        linarith
  -- the functional converges
  have hareaconv : Tendsto (fun j => polyAreaθ θ ω Θ (Ks (φ j))) atTop
      (𝓝 (polyAreaθ θ ω Θ L)) := by
    simp only [polyAreaθ_eq_areaHθ hP (hKs _).1, polyAreaθ_eq_areaHθ hP hLpoly.1]
    refine tendsto_areaH_of_tendstoθ hP
      (c := fun j => min 1 (Metric.hausdorffDist (Ks (φ j)) L))
      (fun j => le_min zero_le_one Metric.hausdorffDist_nonneg) ?_ ?_
    · have hev : ∀ᶠ j in atTop, Metric.hausdorffDist (Ks (φ j)) L ≤ 1 :=
        hLtend.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))
      filter_upwards [hev] with j hj
      refine ⟨fun s _ => ?_, min_le_left _ _⟩
      rw [min_eq_right hj]
      exact abs_supportFn_sub_le_hausdorffDist (hKs (φ j)).1.isCompact hLc
        (hKs (φ j)).1.nonempty hLne s
    · have : Tendsto (fun j => min 1 (Metric.hausdorffDist (Ks (φ j)) L)) atTop (𝓝 (min 1 0)) :=
        tendsto_const_nhds.min hLtend
      simpa using this
  have hFconv : Tendsto (fun j => F (Ks (φ j))) atTop (𝓝 (F L)) :=
    hareaconv.sub (tendsto_penaltyθ hconv)
  have hle : ∀ j, F (Ks (φ j)) ≤ A' := fun j =>
    le_csSup hbdd ⟨Ks (φ j), hKs (φ j), hKB (φ j), hKM (φ j), rfl⟩
  have hge : Tendsto (fun j : ℕ => A' - 1 / (φ j + 1)) atTop (𝓝 A') := by
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / (φ j + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    simpa using tendsto_const_nhds.sub h1
  have hFL : F L = A' := by
    refine le_antisymm (le_of_tendsto_of_tendsto' hFconv tendsto_const_nhds hle) ?_
    exact le_of_tendsto_of_tendsto' hge hFconv fun j => (hKlt (φ j)).le
  -- the maximizer
  refine ⟨L, hLpoly, hLB, fun K' hK' hK'B => ?_⟩
  change F K' ≤ F L
  rw [hFL]
  by_cases hK'M : M ≤ F K'
  · exact le_csSup hbdd ⟨K', hK', hK'B, hK'M, rfl⟩
  · exact (le_of_lt (not_le.1 hK'M)).trans hMA

/-! ## Convergence to `K*` -/

theorem card_uniformAngles_le (ω : ℝ) (n : ℕ) : ((uniformAngles ω n).card : ℝ) ≤ n := by
  have h1 : (uniformAngles ω n).card ≤ (Finset.Ioo 0 n).card := Finset.card_image_le
  rw [Nat.card_Ioo] at h1
  exact_mod_cast h1.trans (Nat.sub_le n 1)

theorem div_mul_card_le (hω : 0 ≤ ω) (n : ℕ) : ω / n * (uniformAngles ω n).card ≤ ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hω]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left (card_uniformAngles_le ω n) hω

/-- The squared discrepancy of `L` against `K*` at time `t`, the integrand of the limit of the
penalties (12.1). -/
def discθ (θ : ℝ) (Kstar L : Set ℝ²) (t : ℝ) : ℝ :=
  (supportFn L (al θ t) - supportFn Kstar (al θ t)) ^ 2 +
    (supportFn L (be t) - supportFn Kstar (be t)) ^ 2

/-- The mesh sums of the discrepancy of `L` are controlled by the penalty of a nearby `K`:
`δ_n ∑_{t ∈ Θ_n} g_L(t) ≤ 2 P_n(K) + 4 ω d_H(K, L)²`. -/
theorem meshSum_discθ_le (hω : 0 ≤ ω) (n : ℕ) {Kstar K L : Set ℝ²} (hKc : IsCompact K)
    (hLc : IsCompact L) (hKne : K.Nonempty) (hLne : L.Nonempty) :
    ω / n * ∑ t ∈ uniformAngles ω n, discθ θ Kstar L t ≤
      2 * penaltyθ θ ω n Kstar K + 4 * ω * Metric.hausdorffDist K L ^ 2 := by
  set d := Metric.hausdorffDist K L with hd
  have hδ : 0 ≤ ω / n := div_nonneg hω (Nat.cast_nonneg n)
  have hpt : ∀ s, (supportFn L s - supportFn Kstar s) ^ 2 ≤
      2 * (supportFn K s - supportFn Kstar s) ^ 2 + 2 * d ^ 2 := by
    intro s
    have h1 := abs_le.1 (abs_supportFn_sub_le_hausdorffDist hKc hLc hKne hLne s)
    have h2 : (supportFn K s - supportFn L s) ^ 2 ≤ d ^ 2 := by
      rw [← hd] at h1
      nlinarith [h1.1, h1.2, (Metric.hausdorffDist_nonneg : 0 ≤ Metric.hausdorffDist K L)]
    nlinarith [sq_nonneg (supportFn K s - supportFn Kstar s + (supportFn K s - supportFn L s))]
  have hsum : ∑ t ∈ uniformAngles ω n, discθ θ Kstar L t ≤
      2 * ∑ t ∈ uniformAngles ω n, ((supportFn K (al θ t) - supportFn Kstar (al θ t)) ^ 2 +
        (supportFn K (be t) - supportFn Kstar (be t)) ^ 2) +
      4 * d ^ 2 * (uniformAngles ω n).card := by
    rw [Finset.mul_sum, mul_comm (4 * d ^ 2), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have := hpt (al θ t)
    have := hpt (be t)
    simp only [discθ]
    linarith
  have hcard := div_mul_card_le hω n
  calc ω / n * ∑ t ∈ uniformAngles ω n, discθ θ Kstar L t
      ≤ ω / n * (2 * ∑ t ∈ uniformAngles ω n,
          ((supportFn K (al θ t) - supportFn Kstar (al θ t)) ^ 2 +
            (supportFn K (be t) - supportFn Kstar (be t)) ^ 2) +
          4 * d ^ 2 * (uniformAngles ω n).card) := mul_le_mul_of_nonneg_left hsum hδ
    _ = 2 * penaltyθ θ ω n Kstar K + 4 * d ^ 2 * (ω / n * (uniformAngles ω n).card) := by
        rw [penaltyθ]; ring
    _ ≤ 2 * penaltyθ θ ω n Kstar K + 4 * d ^ 2 * ω :=
        by have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)
           linarith
    _ = 2 * penaltyθ θ ω n Kstar K + 4 * ω * d ^ 2 := by ring

/-- **Lemma 12.2.3, convergence.** Let `B` be compact and contain every comparison polygon
`C_n`, `n = 2^{k+2}`. Then every choice of penalized maximizers `K_n` in `B` converges to `K*`
in the Hausdorff distance. -/
theorem tendsto_of_isPenalMaxθ (hs : Setup θ ω) {Kstar : Set ℝ²} (hmax : IsMaxCapθ θ ω Kstar)
    {B : Set ℝ²} (hBc : IsCompact B)
    (hC : ∀ k : ℕ, polyCapθ θ ω (uniformAngles ω (2 ^ (k + 2))) Kstar ⊆ B)
    {Ks : ℕ → Set ℝ²} (hKs : ∀ k, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B (Ks k)) :
    Tendsto (fun k => Metric.hausdorffDist (Ks k) Kstar) atTop (𝓝 0) := by
  have hω := hs.ω_pos
  have hP : ∀ k : ℕ, PolySetupθ θ ω (uniformAngles ω (2 ^ (k + 2))) := polySetup_dyadic hs
  set M := areaθ θ ω Kstar with hM
  have hMq : (1 : ℝ) / 4 ≤ M := quarter_le_areaθ_of_isMaxCapθ hs hmax
  have hpen0 : ∀ k K, 0 ≤ penaltyθ θ ω (2 ^ (k + 2)) Kstar K := fun k K =>
    penaltyθ_nonneg hω.le _ _ K
  -- the comparison polygons: `A_n(K_n) − P_n(K_n) ≥ M`
  have hval : ∀ k, M ≤ polyAreaθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) -
      penaltyθ θ ω (2 ^ (k + 2)) Kstar (Ks k) := by
    intro k
    have h1 := (hKs k).2.2 _ (isPolyCap_polyCapθ (hP k) hmax.1) (hC k)
    rw [penaltyθ_polyCapθ (hP k) hmax.1, sub_zero, polyAreaθ_polyCapθ (hP k) hmax.1] at h1
    exact (hmax.1.areaθ_le_polyAreaθ (hP k)).trans h1
  obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall 0
  -- argue by contradiction along a subsequence
  by_contra hnot
  have hfreq : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ Metric.hausdorffDist (Ks k) Kstar := by
    by_contra hno
    push Not at hno
    apply hnot
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hno ε hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    exact hN k hk
  obtain ⟨ε, hε, hfr⟩ := hfreq
  obtain ⟨ψ, hψ, hψε⟩ := Filter.extraction_of_frequently_atTop hfr
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, -, hlim⟩ :=
    exists_tendsto_hausdorffDist (K := fun j => Ks (ψ j)) (fun j => (hKs (ψ j)).1.1.isCompact)
      (fun j => (hKs (ψ j)).1.1.nonempty) (fun j => (hKs (ψ j)).1.1.convex)
      (fun j => ((hKs (ψ j)).2.1).trans hR)
  set κ : ℕ → ℕ := fun j => ψ (φ j) with hκ
  have hκmono : StrictMono κ := hψ.comp hφ
  set n : ℕ → ℕ := fun j => 2 ^ (κ j + 2) with hn
  have hnmono : StrictMono n := fun i j hij =>
    Nat.pow_lt_pow_right (by norm_num) (by have := hκmono hij; omega)
  have hn1 : ∀ j, 1 < n j := fun j => Nat.one_lt_two_pow (by omega)
  -- the limit is an ω-cap
  have hq : ∀ j, (1 : ℝ) / 4 ≤ polyAreaθ θ ω (uniformAngles ω (n j)) (Ks (κ j)) := by
    intro j
    have h1 := hval (κ j)
    have h2 := hpen0 (κ j) (Ks (κ j))
    linarith
  have hvol : ENNReal.ofReal ((1 : ℝ) / 4) ≤ volume L :=
    le_volume_of_tendsto_hausdorffDist (fun j => (hKs (κ j)).1.1.isCompact)
      (fun j => (hKs (κ j)).1.1.nonempty) hLc hLne hlim
      (Eventually.of_forall (fun j =>
        ofReal_le_volume_of_polyAreaθ (hP (κ j)) (hKs (κ j)).1 (hq j))).frequently
  have hLvol : volume L ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, ENNReal.ofReal_eq_zero] at hvol
    norm_num at hvol
  have hLcap : IsCapθ θ ω L :=
    isCap_of_tendstoθ (fun j => (hKs (κ j)).1.1) hLc hLne hLconv hLvol hlim
  -- the penalties tend to zero
  have hpen : Tendsto (fun j => penaltyθ θ ω (n j) Kstar (Ks (κ j))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
      lt_of_lt_of_le ha (hpen0 _ _), fun a ha => ?_⟩
    filter_upwards [eventually_polyAreaθ_le hs hLcap hnmono hn1 (fun j => (hKs (κ j)).1) hlim
      (half_pos ha)] with j hj
    have h1 := hval (κ j)
    have h2 := hmax.2 L hLcap
    linarith
  -- the mesh sums of the discrepancy tend to zero
  have hg0 : ∀ t, 0 ≤ discθ θ Kstar L t := fun t =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmesh : Tendsto (fun j => ω / n j * ∑ t ∈ uniformAngles ω (n j), discθ θ Kstar L t)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun j => 2 * penaltyθ θ ω (n j) Kstar (Ks (κ j)) +
        4 * ω * Metric.hausdorffDist (Ks (κ j)) L ^ 2) atTop (𝓝 0) := by
      have := (hpen.const_mul 2).add ((hlim.pow 2).const_mul (4 * ω))
      simpa using this
    refine squeeze_zero (fun j => mul_nonneg (div_nonneg hω.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun t _ => hg0 t)) (fun j => ?_) hup
    exact meshSum_discθ_le hω.le (n j) (hKs (κ j)).1.1.isCompact hLc
      (hKs (κ j)).1.1.nonempty hLne
  have hgc : Continuous (discθ θ Kstar L) := by
    have h1 := continuous_supportFn hLc hLne
    have h2 := continuous_supportFn hmax.1.isCompact hmax.1.nonempty
    have hal : Continuous (al θ) := by unfold al; fun_prop
    have hbe : Continuous be := by unfold be; fun_prop
    unfold discθ
    exact (((h1.comp hal).sub (h2.comp hal)).pow 2).add (((h1.comp hbe).sub (h2.comp hbe)).pow 2)
  have hzero := eq_zero_of_tendsto_meshSum hω hgc hg0 hnmono.tendsto_atTop hmesh
  -- the supports agree on `J`, so `L = K*`
  have hsupp : ∀ φ ∈ capN θ ω, supportFn L φ = supportFn Kstar φ := by
    intro φ hφ
    rcases hφ with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hφ
    · have h := hzero t ht
      unfold discθ at h
      nlinarith [sq_nonneg (supportFn L (al θ t) - supportFn Kstar (al θ t)),
        sq_nonneg (supportFn L (be t) - supportFn Kstar (be t))]
    · have h := hzero t ht
      unfold discθ at h
      nlinarith [sq_nonneg (supportFn L (al θ t) - supportFn Kstar (al θ t)),
        sq_nonneg (supportFn L (be t) - supportFn Kstar (be t))]
    · rcases hφ with rfl | rfl
      · rw [hLcap.supp_end_pi, hmax.1.supp_end_pi]
      · rw [hLcap.supp_floor, hmax.1.supp_floor]
  have hLeq : L = Kstar := by
    ext p
    rw [hLcap.mem_iff, hmax.1.mem_iff]
    exact forall₂_congr fun φ hφ => by rw [hsupp φ hφ]
  -- contradiction
  rw [hLeq] at hlim
  have hbad : ∀ j, ε ≤ Metric.hausdorffDist (Ks (κ j)) Kstar := fun j => hψε (φ j)
  have := ge_of_tendsto' hlim hbad
  linarith

/-! ## Lemma 12.2.3 -/

/-- **Lemma 12.2.3** (penalized selection). The box is a closed disc `B` about the origin
containing `C_4` in its interior; refinement gives `K* ⊆ C_n ⊆ C_4`. -/
theorem lemma1223 : Lemma1223 := by
  intro θ ω Kstar hs hmax
  have hP4 : PolySetupθ θ ω (uniformAngles ω (2 ^ (0 + 2))) := polySetup_dyadic hs 0
  set C4 := polyCapθ θ ω (uniformAngles ω (2 ^ (0 + 2))) Kstar with hC4
  obtain ⟨R, hR⟩ := (isCompact_polyCapθ hP4 hmax.1).isBounded.subset_ball 0
  have hsub : ∀ k : ℕ, uniformAngles ω (2 ^ (0 + 2)) ⊆ uniformAngles ω (2 ^ (k + 2)) :=
    fun k => uniformAngles_mono (by positivity) (by positivity) (pow_dvd_pow 2 (by omega))
  have hC : ∀ k : ℕ, polyCapθ θ ω (uniformAngles ω (2 ^ (k + 2))) Kstar ⊆
      Metric.closedBall 0 R := fun k =>
    ((polyCapθ_anti (hsub k) Kstar).trans hR).trans Metric.ball_subset_closedBall
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_, fun k => ?_, fun Ks hKs => ?_⟩
  · exact ((hmax.1.subset_polyCapθ _).trans hR).trans Metric.ball_subset_interior_closedBall
  · exact exists_isPenalMaxθ hs hmax (Nat.one_lt_two_pow (by omega)) (hC k)
  · exact tendsto_of_isPenalMaxθ hs hmax (isCompact_closedBall 0 R) hC hKs

end AngledSofa.Acute
