import SofaProof.Acute.Eq12PenDefect
import SofaProof.Paper.Ch12_L1222

/-!
# Lemma 12.2.3 (penalized selection) and Proposition 12.2.4 (total defect), as printed

Fix `0 < ω ≤ θ ≤ π/2` (`Acute.Setup θ ω`) and a maximizer `K*` (Definition 12.2.1,
`Acute.IsMaxCapθ`) with value `M = A(K*) = µ_ω` (`isMaxCapθ_iff_muOmega`). Write
`δ_n = ω/n`, `Θ_n = {jδ_n : 1 ≤ j < n}` (`Acute.uniformAngles ω n`), `n ≥ 4` a power of two
(`n = 2^(k+2)`), `A_n = A_{Θ_n}` (`Acute.polyAreaθ`), and the penalty (12.1)
`P_n(K) = δ_n ∑_{t ∈ Θ_n} ∑_{ξ ∈ {α, β}} (h_K(ξ(t)) − h_{K*}(ξ(t)))²` (`Acute.penaltyθ`). `C_n` is
the polygon cap of `K*` on `Θ_n` (`Acute.polyCapθ θ ω Θ_n K*`), and `B` is a fixed closed box
containing `C_4` in its interior.

**Lemma 12.2.3 (Penalized selection).** Among polygon caps in `B` on the mesh `Θ_n`, the
functional `A_n − P_n` attains its maximum. Every choice of maximizers `K_n` satisfies
`A_n(K_n) − P_n(K_n) ≥ M`, `K_n → K*`, `P_n(K_n) → 0`. Write `η_n = d_H(K_n, K*)`. For large `n`
the box permits all sufficiently small variations of `K_n`. If a variation changes the sampled
supports by at most `r` on `m` normals and leaves the others fixed, the increase in `A_n` is at
most `m δ_n (2 η_n r + r²)` (12.2).

**Proposition 12.2.4 (Total defect).** For all sufficiently large `n`,
`E_{Θ_n}(K_n) ≤ C_{θ,ω,B} η_n`. In particular the total positive defect tends to zero.

## Conventions and departures

* The box: any compact `B` with `C_4 ⊆ int B` (a closed box is one). The existence of such a
  box is `Acute.lemma1223` (a closed disc).
* A penalized maximizer on `Θ_n` in `B` is `Acute.IsPenalMaxθ θ ω n K* B K`.
* "The box permits all sufficiently small variations": there is `ρ > 0` such that for all large
  `n` the closed `ρ`-neighborhood of `K_n` lies in `B`.
* (12.2): the variation is any polygon cap `K'` on `Θ_n` in `B`; the sampled normals are
  `α(Θ_n) ∪ β(Θ_n)` (the normals of the penalty); the `m` changed normals form a finset `N`
  (`m = #N`), off which the sampled supports of `K'` and `K_n` agree. This is the printed
  bound for the increase of `A_n`; its proof uses only the maximality of `K_n`.
* Proposition 12.2.4: the constant `C = 16 ω + 8 ω (2R + 1 + c_{θ,ω})`, with `B ⊆ B̄(0, R)` and
  `c_{θ,ω}` = `Acute.cwθ θ ω`, depends only on `θ`, `ω` and `B` (and the fixed `K*`); it is
  chosen before the sequence `K_n`. The printed proof's `C = 4ω + 2·4ω(D + b)` is replaced by
  this (cruder) constant. `E_Θ` is `Acute.totalDefectθ`.

The obtuse version of Lemma 12.2.3 (`ω = θ`, `π/2 < θ < π`) is
`Obtuse.PatternI.C2076.lem1223O` (for `θ ≤ θc`, as used by Proposition 20.3.1).

## Main statements

* `exists_isPenalMaxθ_of_isCompact`: existence on a fixed mesh, for any compact `B ⊇ C_n`.
* `penalMax_variation`: the bound (12.2).
* `lemma1223_full`: **Lemma 12.2.3** as printed.
* `prop1224_full`: **Proposition 12.2.4** as printed (uniform constant).
-/

noncomputable section

open Real Set MeasureTheory Filter Topology Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Paper

open AngledSofa.Acute

variable {θ ω : ℝ}

/-- A Hausdorff limit of compact sets contained in a closed set `B` lies in `B`. -/
theorem subset_of_tendsto_hausdorffDist_closed {B L : Set ℝ²} (hB : IsClosed B) {Ks : ℕ → Set ℝ²}
    (hKc : ∀ j, IsCompact (Ks j)) (hKne : ∀ j, (Ks j).Nonempty) (hLc : IsCompact L)
    (hLne : L.Nonempty) (hKB : ∀ j, Ks j ⊆ B)
    (htend : Tendsto (fun j => Metric.hausdorffDist (Ks j) L) atTop (𝓝 0)) : L ⊆ B := by
  intro x hx
  have hBne : B.Nonempty := (hKne 0).mono (hKB 0)
  rw [← hB.closure_eq, Metric.mem_closure_iff_infDist_zero hBne]
  refine le_antisymm (ge_of_tendsto' htend fun j => ?_) Metric.infDist_nonneg
  have h1 : Metric.infDist x B ≤ Metric.infDist x (Ks j) :=
    Metric.infDist_le_infDist_of_subset (hKB j) (hKne j)
  have h2 : Metric.infDist x (Ks j) ≤ Metric.hausdorffDist L (Ks j) :=
    Metric.infDist_le_hausdorffDist_of_mem hx
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hLne (hKne j) hLc.isBounded
        (hKc j).isBounded)
  rw [Metric.hausdorffDist_comm] at h2
  linarith

/-- **Lemma 12.2.3, existence on a fixed mesh**, for any compact `B` containing the comparison
polygon `C_n`: the functional `A_n − P_n` attains its maximum among the polygon caps in `B` on
`Θ_n`, `n ≥ 2`. (The proof is that of `Acute.exists_isPenalMaxθ`, where `B` is a disc.) -/
theorem exists_isPenalMaxθ_of_isCompact (hs : Setup θ ω) {Kstar : Set ℝ²}
    (hmax : IsMaxCapθ θ ω Kstar) {n : ℕ} (hn : 1 < n) {B : Set ℝ²} (hBc : IsCompact B)
    (hC : polyCapθ θ ω (uniformAngles ω n) Kstar ⊆ B) :
    ∃ K, IsPenalMaxθ θ ω n Kstar B K := by
  classical
  set Θ := uniformAngles ω n with hΘ
  have hP : PolySetupθ θ ω Θ := ⟨hs, uniformAngles_isAngleSet hs.ω_pos hn⟩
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
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall 0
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
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, -, hLtend⟩ :=
    exists_tendsto_hausdorffDist (K := Ks) (fun j => (hKs j).1.isCompact)
      (fun j => (hKs j).1.nonempty) (fun j => (hKs j).1.convex) (fun j => (hKB j).trans hR)
  have hLB : L ⊆ B := subset_of_tendsto_hausdorffDist_closed hBc.isClosed
    (fun j => (hKs (φ j)).1.isCompact) (fun j => (hKs (φ j)).1.nonempty) hLc hLne
    (fun j => hKB (φ j)) hLtend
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


/-- `α(Θ)` and `β(Θ)` are disjoint for `Θ ⊆ (0, ω)`, `ω ≤ θ`. -/
theorem disjoint_image_al_be {Θ : Finset ℝ} (hP : PolySetupθ θ ω Θ) :
    Disjoint (Θ.image (al θ)) (Θ.image be) := by
  rw [Finset.disjoint_left]
  intro ξ h1 h2
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨t', ht', he⟩ := Finset.mem_image.1 h2
  have h3 := hP.mem_Θ ht
  have h4 := hP.mem_Θ ht'
  have h5 := hP.setup.ω_le
  simp only [al, be] at he
  linarith [h3.2, h4.1]

/-- **The variation bound (12.2)** of Lemma 12.2.3: let `K` be a penalized maximizer on `Θ_n`
in `B` with `η = d_H(K, K*)`, and let `K'` be a polygon cap on `Θ_n` in `B` whose sampled supports
(at `α(Θ_n) ∪ β(Θ_n)`) differ from those of `K` by at most `r` on a set `N` of `m = #N` normals
and agree off `N`. Then `A_n(K') − A_n(K) ≤ m δ_n (2 η r + r²)`. -/
theorem penalMax_variation (hs : Setup θ ω) {n : ℕ} (hn : 1 < n) {Kstar B K K' : Set ℝ²}
    (hKs : IsCompact Kstar) (hKsne : Kstar.Nonempty) (hK : IsPenalMaxθ θ ω n Kstar B K)
    (hK' : IsPolyCapθ θ ω (uniformAngles ω n) K') (hK'B : K' ⊆ B) {r : ℝ} (hr : 0 ≤ r)
    (N : Finset ℝ)
    (hvar : ∀ t ∈ uniformAngles ω n, ∀ ξ ∈ ({al θ t, be t} : Set ℝ),
      (ξ ∈ N → |supportFn K' ξ - supportFn K ξ| ≤ r) ∧
        (ξ ∉ N → supportFn K' ξ = supportFn K ξ)) :
    polyAreaθ θ ω (uniformAngles ω n) K' - polyAreaθ θ ω (uniformAngles ω n) K ≤
      N.card * (ω / n) * (2 * Metric.hausdorffDist K Kstar * r + r ^ 2) := by
  classical
  set Θ := uniformAngles ω n with hΘ
  have hP : PolySetupθ θ ω Θ := ⟨hs, uniformAngles_isAngleSet hs.ω_pos hn⟩
  set η := Metric.hausdorffDist K Kstar with hη
  have hη0 : 0 ≤ η := Metric.hausdorffDist_nonneg
  have hδ : 0 ≤ ω / n := div_nonneg hs.ω_pos.le (Nat.cast_nonneg n)
  set ρ : ℝ → ℝ := fun ξ => if ξ ∈ N then r else 0 with hρ
  have hρb : ∀ t ∈ Θ, ∀ ξ ∈ ({al θ t, be t} : Set ℝ),
      |supportFn K' ξ - supportFn K ξ| ≤ ρ ξ := by
    intro t ht ξ hξ
    by_cases hN : ξ ∈ N
    · simp only [hρ, if_pos hN]; exact (hvar t ht ξ hξ).1 hN
    · simp only [hρ, if_neg hN, (hvar t ht ξ hξ).2 hN, sub_self, abs_zero, le_refl]
  have hpen := penaltyθ_sub_le (θ := θ) hs.ω_pos.le n (Kstar := Kstar) (K := K) (K0 := K') ρ
    (fun t ht => ⟨hρb t ht _ (Set.mem_insert _ _), hρb t ht _ (Set.mem_insert_of_mem _ rfl)⟩)
    (fun ξ => abs_supportFn_sub_le_hausdorffDist hK.1.1.isCompact hKs hK.1.1.nonempty hKsne ξ)
  set c := 2 * η * r + r ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set f : ℝ → ℝ := fun ξ => if ξ ∈ N then c else 0 with hf
  have hterm : ∀ ξ, 2 * η * ρ ξ + ρ ξ ^ 2 = f ξ := by
    intro ξ; simp only [hρ, hf, hc]; split_ifs <;> ring
  have hpen' : penaltyθ θ ω n Kstar K' - penaltyθ θ ω n Kstar K ≤
      ω / n * ∑ t ∈ Θ, (f (al θ t) + f (be t)) := by
    convert hpen using 3 with t
    rw [hterm, hterm]
  have hsum : ∑ t ∈ Θ, (f (al θ t) + f (be t)) ≤ N.card * c := by
    rw [Finset.sum_add_distrib,
      ← Finset.sum_image (f := f) (fun a _ b _ h => al_injective θ h),
      ← Finset.sum_image (f := f) (fun a _ b _ h => be_injective h),
      ← Finset.sum_union (disjoint_image_al_be hP)]
    simp only [hf]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc0
    exact_mod_cast Finset.card_le_card fun ξ hξ => (Finset.mem_filter.1 hξ).2
  have hmaxK := hK.2.2 K' hK' hK'B
  have h1 : ω / n * ∑ t ∈ Θ, (f (al θ t) + f (be t)) ≤ ω / n * (N.card * c) :=
    mul_le_mul_of_nonneg_left hsum hδ
  have e : (N.card : ℝ) * (ω / n) * c = ω / n * (N.card * c) := by ring
  rw [e]
  linarith [hpen']

/-- **Lemma 12.2.3 (Penalized selection)**, as printed, for `0 < ω ≤ θ ≤ π/2`, a maximizer `K*`
with value `M = A(K*)`, and a compact box `B` with `C_4 ⊆ int B`. On every mesh `Θ_n`,
`n = 2^(k+2) ≥ 4`, the functional `A_n − P_n` attains its maximum among the polygon caps in `B`.
Every choice of maximizers `K_n` satisfies `A_n(K_n) − P_n(K_n) ≥ M`, `K_n → K*`,
`P_n(K_n) → 0`; for large `n` a closed `ρ`-neighborhood of `K_n` lies in `B`; and the variation
bound (12.2) holds. -/
theorem lemma1223_full (hs : Setup θ ω) {Kstar : Set ℝ²} (hmax : IsMaxCapθ θ ω Kstar)
    {B : Set ℝ²} (hBc : IsCompact B)
    (hB4 : polyCapθ θ ω (uniformAngles ω 4) Kstar ⊆ interior B) :
    (∀ k : ℕ, ∃ K, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B K) ∧
    ∀ Ks : ℕ → Set ℝ², (∀ k, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B (Ks k)) →
      (∀ k, areaθ θ ω Kstar ≤ polyAreaθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) -
        penaltyθ θ ω (2 ^ (k + 2)) Kstar (Ks k)) ∧
      Tendsto (fun k => Metric.hausdorffDist (Ks k) Kstar) atTop (𝓝 0) ∧
      Tendsto (fun k => penaltyθ θ ω (2 ^ (k + 2)) Kstar (Ks k)) atTop (𝓝 0) ∧
      (∃ ρ > 0, ∀ᶠ k in atTop, ∀ y ∈ Ks k, Metric.closedBall y ρ ⊆ B) ∧
      (∀ k (K' : Set ℝ²), IsPolyCapθ θ ω (uniformAngles ω (2 ^ (k + 2))) K' → K' ⊆ B →
        ∀ r : ℝ, 0 ≤ r → ∀ N : Finset ℝ,
        (∀ t ∈ uniformAngles ω (2 ^ (k + 2)), ∀ ξ ∈ ({al θ t, be t} : Set ℝ),
          (ξ ∈ N → |supportFn K' ξ - supportFn (Ks k) ξ| ≤ r) ∧
            (ξ ∉ N → supportFn K' ξ = supportFn (Ks k) ξ)) →
        polyAreaθ θ ω (uniformAngles ω (2 ^ (k + 2))) K' -
            polyAreaθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) ≤
          N.card * (ω / (2 ^ (k + 2) : ℕ)) *
            (2 * Metric.hausdorffDist (Ks k) Kstar * r + r ^ 2)) := by
  have hω := hs.ω_pos
  have hKc := hmax.1.isCompact
  have hKne := hmax.1.nonempty
  have hP : ∀ k : ℕ, PolySetupθ θ ω (uniformAngles ω (2 ^ (k + 2))) := polySetup_dyadic hs
  have hn1 : ∀ k : ℕ, 1 < 2 ^ (k + 2) := fun k => Nat.one_lt_two_pow (by omega)
  have hC : ∀ k : ℕ, polyCapθ θ ω (uniformAngles ω (2 ^ (k + 2))) Kstar ⊆ B := fun k =>
    ((polyCapθ_anti (uniformAngles_four_subset ω k) Kstar).trans hB4).trans interior_subset
  have hint : Kstar ⊆ interior B := (hmax.1.subset_polyCapθ _).trans hB4
  refine ⟨fun k => exists_isPenalMaxθ_of_isCompact hs hmax (hn1 k) hBc (hC k),
    fun Ks hKs => ?_⟩
  -- `A_n(K_n) − P_n(K_n) ≥ M` (comparison polygon)
  have hval : ∀ k, areaθ θ ω Kstar ≤ polyAreaθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) -
      penaltyθ θ ω (2 ^ (k + 2)) Kstar (Ks k) := by
    intro k
    have h1 := (hKs k).2.2 _ (isPolyCap_polyCapθ (hP k) hmax.1) (hC k)
    rw [penaltyθ_polyCapθ (hP k) hmax.1, sub_zero, polyAreaθ_polyCapθ (hP k) hmax.1] at h1
    exact (hmax.1.areaθ_le_polyAreaθ (hP k)).trans h1
  have hlim := tendsto_of_isPenalMaxθ hs hmax hBc hC hKs
  refine ⟨hval, hlim, ?_, ?_, fun k K' hK' hK'B r hr N hvar =>
    penalMax_variation hs (hn1 k) hKc hKne (hKs k) hK' hK'B hr N hvar⟩
  · -- `P_n(K_n) → 0`
    have hpen0 : ∀ k K, 0 ≤ penaltyθ θ ω (2 ^ (k + 2)) Kstar K := fun k K =>
      penaltyθ_nonneg hω.le _ _ K
    have hnmono : StrictMono fun k : ℕ => 2 ^ (k + 2) := fun i j hij =>
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
      lt_of_lt_of_le ha (hpen0 _ _), fun a ha => ?_⟩
    filter_upwards [eventually_polyAreaθ_le hs hmax.1 hnmono hn1 (fun k => (hKs k).1) hlim
      (half_pos ha)] with k hk
    have h1 := hval k
    linarith
  · -- the margin
    obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open isOpen_interior hint
    refine ⟨ρ / 4, by positivity, ?_⟩
    filter_upwards [hlim.eventually (eventually_lt_nhds (half_pos hρ))] with k hk2
    intro y hy x hx
    apply interior_subset
    apply hthick
    rw [Metric.mem_thickening_iff_infDist_lt hKne]
    have h1 : Metric.infDist y Kstar ≤ Metric.hausdorffDist (Ks k) Kstar :=
      Metric.infDist_le_hausdorffDist_of_mem hy
        (hausdorffEDist_ne_top_of_isCompact (hKs k).1.1.isCompact hKc (hKs k).1.1.nonempty hKne)
    have h2 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Kstar)
    have h3 := Metric.mem_closedBall.1 hx
    linarith

/-- **Proposition 12.2.4 (Total defect)**, as printed, for `0 < ω ≤ θ ≤ π/2`, a maximizer `K*`
and a compact box `B` with `C_4 ⊆ int B`: there is a constant `C = C_{θ,ω,B}` such that for every
choice of penalized maximizers `K_n` (Lemma 12.2.3), `E_{Θ_n}(K_n) ≤ C η_n` for all sufficiently
large `n`, `η_n = d_H(K_n, K*)`. In particular the total positive defect tends to zero. -/
theorem prop1224_full (hs : Setup θ ω) {Kstar : Set ℝ²} (hmax : IsMaxCapθ θ ω Kstar)
    {B : Set ℝ²} (hBc : IsCompact B)
    (hB4 : polyCapθ θ ω (uniformAngles ω 4) Kstar ⊆ interior B) :
    ∃ C : ℝ, ∀ Ks : ℕ → Set ℝ², (∀ k, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B (Ks k)) →
      (∀ᶠ k in atTop, totalDefectθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) ≤
        C * Metric.hausdorffDist (Ks k) Kstar) ∧
      Tendsto (fun k => totalDefectθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k)) atTop (𝓝 0) := by
  have hω := hs.ω_pos
  have hKc := hmax.1.isCompact
  have hKne := hmax.1.nonempty
  have hint : Kstar ⊆ interior B := (hmax.1.subset_polyCapθ _).trans hB4
  obtain ⟨R₁, hR₁⟩ := hBc.isBounded.subset_closedBall 0
  set R := max R₁ 0 with hRdef
  have hRB : B ⊆ Metric.closedBall 0 R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open isOpen_interior hint
  have hvol : volume Kstar ≠ 0 := by
    intro h0
    have h1 := quarter_le_areaθ_of_isMaxCapθ hs hmax
    rw [areaθ, h0, ENNReal.toReal_zero] at h1
    have h2 := ENNReal.toReal_nonneg (a := volume (nicheθ θ ω Kstar))
    linarith
  obtain ⟨z, r, hr, hball⟩ := exists_closedBall_subset hmax.1.convex hvol
  set L := 2 * R + 1 + cwθ θ ω with hL
  have hL0 : 0 ≤ L := by have := cwθ_nonneg hs; rw [hL]; linarith
  refine ⟨16 * ω + 8 * ω * L, fun Ks hKs => ?_⟩
  have hlim := ((lemma1223_full hs hmax hBc hB4).2 Ks hKs).2.1
  have hev : ∀ᶠ k in atTop, totalDefectθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) ≤
      (16 * ω + 8 * ω * L) * Metric.hausdorffDist (Ks k) Kstar := by
    filter_upwards [hlim.eventually (eventually_le_nhds (half_pos hr)),
      hlim.eventually (eventually_lt_nhds (half_pos hρ))] with k hk1 hk2
    set n : ℕ := 2 ^ (k + 2) with hn
    have hP : PolySetupθ θ ω (uniformAngles ω n) := polySetup_dyadic hs k
    have hK := hKs k
    set η := Metric.hausdorffDist (Ks k) Kstar with hη
    have hη0 : 0 ≤ η := Metric.hausdorffDist_nonneg
    have hKkc := hK.1.1.isCompact
    have hKkne := hK.1.1.nonempty
    have hballK : Metric.closedBall z (r / 2) ⊆ Ks k :=
      closedBall_subset_of_hausdorffDist hKc hKne hKkc hK.1.1.convex hKkne hr.le hball hk1
    have hRK : Ks k ⊆ Metric.closedBall 0 R := hK.2.1.trans hRB
    have hmargin : ∀ y ∈ Ks k, Metric.closedBall y (ρ / 4) ⊆ B := by
      intro y hy x hx
      apply interior_subset
      apply hthick
      rw [Metric.mem_thickening_iff_infDist_lt hKne]
      have h1 : Metric.infDist y Kstar ≤ η := Metric.infDist_le_hausdorffDist_of_mem hy
        (hausdorffEDist_ne_top_of_isCompact hKkc hKc hKkne hKne)
      have h2 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Kstar)
      have h3 := Metric.mem_closedBall.1 hx
      linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_two_pow
    have hδn : ω / n ≤ ω := div_le_self hω.le hn1
    have hA : 0 ≤ 4 * (ω / n) * η := by positivity
    have hB : 0 ≤ 4 * ω * L * η := by positivity
    have hbound : ∀ φ ∈ diamondθFin θ ω (uniformAngles ω n),
        max (defectθ θ ω (uniformAngles ω n) (Ks k) φ) 0 ≤
          4 * (ω / n) * η + (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0) := by
      intro φ hφ
      by_cases hF : φ ∈ fanθFin θ ω
      · rw [if_pos hF]
        refine max_le ?_ (by linarith)
        by_cases hσ : 0 < sigmaHθ θ ω (uniformAngles ω n) (supportFn (Ks k)) φ
        · have := defectθ_le_pinned hP hKc hKne hK hR0 (half_pos hr) (by positivity : 0 < ρ / 4)
            hballK hRK hmargin hF hσ
          linarith
        · have hτ := tauH_nonnegθ hP hK.1 hφ
          rw [defectθ, edgeLength_eq_sigmaHθ hP hK.1 hφ, tauθ_eq_tauHθ hP hK.1 hφ]
          linarith [not_lt.1 hσ]
      · rw [if_neg hF, add_zero]
        exact max_le (defectθ_le_floating hP hKc hKne hK hR0 (half_pos hr)
          (by positivity : 0 < ρ / 4) hballK hRK hmargin hφ hF) hA
    have hcardD := card_diamondθFin_le θ ω (uniformAngles ω n)
    have hfan := sum_ite_fan_le θ ω (uniformAngles ω n) hB
    have hcard := div_mul_card_le hω.le n
    unfold totalDefectθ
    calc ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n),
          max (defectθ θ ω (uniformAngles ω n) (Ks k) φ) 0
        ≤ ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n),
            (4 * (ω / n) * η + (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0)) :=
          Finset.sum_le_sum hbound
      _ = (diamondθFin θ ω (uniformAngles ω n)).card * (4 * (ω / n) * η) +
            ∑ φ ∈ diamondθFin θ ω (uniformAngles ω n),
              (if φ ∈ fanθFin θ ω then 4 * ω * L * η else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (uniformAngles ω n).card + 2) * (4 * (ω / n) * η) + 2 * (4 * ω * L * η) :=
          add_le_add (mul_le_mul_of_nonneg_right hcardD hA) hfan
      _ = 8 * (ω / n * (uniformAngles ω n).card) * η + 8 * (ω / n) * η + 8 * ω * L * η := by
          ring
      _ ≤ 8 * ω * η + 8 * ω * η + 8 * ω * L * η := by
          have h1 := mul_le_mul_of_nonneg_right hcard hη0
          have h2 := mul_le_mul_of_nonneg_right hδn hη0
          linarith
      _ = (16 * ω + 8 * ω * L) * η := by ring
  refine ⟨hev, ?_⟩
  have hup : Tendsto (fun k => (16 * ω + 8 * ω * L) * Metric.hausdorffDist (Ks k) Kstar) atTop
      (𝓝 0) := by simpa using hlim.const_mul (16 * ω + 8 * ω * L)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => Finset.sum_nonneg fun _ _ => le_max_right _ _) hev

end AngledSofa.Paper
