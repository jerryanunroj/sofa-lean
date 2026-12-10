import SofaProof.Obtuse.PatternI.C2073Area

/-!
# Lemma 20.7.3: the top edge is not longer than the surviving floor

**Lemma 20.7.3** (The top edge is not longer than the surviving floor):
"`ℓ_top ≤ H¹(S_K ∩ {z₂ = 0})`", where `S_K = K ∖ N(K)`.

## Proof

"Assume `ℓ_top > 0` and fix `0 < η < ℓ_top/2`. Put `D_ε = [T_{L,1} + η, T_{R,1} − η] × [1, 1 + ε]`.
Use the supporting hallways of `S_K ∪ D_ε`. Keep the points of this union above or on the line
`z₂ = ε` that survive every new wedge. The resulting compact set translates down into `S_I`, so
its area cannot exceed `|S_K|`."

We use the supporting hallways of `K ∪ D_ε`, which have the same wedges (`C2073Layer.lean`).

* The rectangle survives (`layer_survives`, using Lemma 20.7.1 at the unchanged times).
* The kept set has area at most `µ*_I = |S_K|` (`volume_kept_le`), so
  `(ℓ_top − 2η) ε ≤ |S_K ∩ {z₂ < ε}| + |L_ε|` (`key_ineq`), where `L_ε` is the set of old points
  lost to the new wedges.
* By compactness of `S_K`, `S_K ∩ {z₂ < ε} ⊆ cl_δ(F) × [0, ε)` for small `ε`, where
  `F = {x : (x, 0) ∈ S_K}` and `cl_δ` is the closed `δ`-thickening.
* `|L_ε| ≤ 2 (δ + Cε) Hε` (`volume_lost_le`), with constants depending on `η` only. This is
  the bound `o(ε)` of the paper ("The additional length lost on almost every vertical line is
  therefore eventually zero, and it is bounded uniformly by `O_η(ε)`. Dominated convergence gives
  an additional area loss `o(ε)`"), obtained directly: the losses concentrate near the single
  abscissae where `A_{(x,0)}(0)`, respectively `B_{(x,0)}(θ)`, vanishes.

Dividing by `ε` and letting `ε ↓ 0`, then `δ ↓ 0` (`|cl_δ(F)| → |F|` for compact `F`; this is the
"upper semicontinuity of the slice lengths of a compact set"), then `η ↓ 0`, gives
`ℓ_top ≤ |F| = H¹(S_K ∩ {z₂ = 0})`.

The proof uses only that `K` is a cap with `A(K) = µ*_I` and Lemma 20.7.1 (`q₂ ≤ 1` on
`[0, θ]`, proved as `C2071.lem2071` from the hypotheses `UnsepMax θ K S`). It does not use the
approximating sequence, Theorem 20.2.3, Proposition 20.5.2 or Proposition 20.6.7.

## Main statements

* `L2073.hausdorff_floor`: `H¹(S_K ∩ {z₂ = 0}) = |F|`.
* `L2073.core`: `ℓ_top ≤ |F|` for a cap with `A(K) = µ*_I` and `q₂ ≤ 1` on `[0, θ]`.
* `lem2073 : Lem2073`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace L2073

variable {θ : ℝ} {K : Set ℝ²}

/-- The surviving floor `F = {x : (x, 0) ∈ S_K}`, as a set of abscissae. -/
def floorSet (θ : ℝ) (K : Set ℝ²) : Set ℝ := {x | (!₂[x, 0] : ℝ²) ∈ K \ nicheI θ K}

theorem isometry_floor : Isometry fun x : ℝ => (!₂[x, 0] : ℝ²) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, dist_self,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg]

/-- `H¹(S_K ∩ {z₂ = 0}) = |F|`. -/
theorem hausdorff_floor (θ : ℝ) (K : Set ℝ²) :
    Measure.hausdorffMeasure 1 ((K \ nicheI θ K) ∩ {z | z 1 = 0}) = volume (floorSet θ K) := by
  have e : (K \ nicheI θ K) ∩ {z | z 1 = 0} =
      (fun x : ℝ => (!₂[x, 0] : ℝ²)) '' floorSet θ K := by
    ext z
    constructor
    · rintro ⟨hz, hz1⟩
      have e : (!₂[z 0, 0] : ℝ²) = z := by
        ext i; fin_cases i
        · simp
        · simpa using hz1.symm
      exact ⟨z 0, show (!₂[z 0, 0] : ℝ²) ∈ K \ nicheI θ K by rw [e]; exact hz, e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, pt_one x 0⟩
  rw [e, isometry_floor.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

theorem isCompact_floorSet (hK : IsCapI θ K) : IsCompact (floorSet θ K) := by
  have hSKc : IsCompact (K \ nicheI θ K) := hK.isCompact.diff (isOpen_nicheI θ K)
  have hcl : IsClosed (floorSet θ K) := hSKc.isClosed.preimage (P2052.continuous_pt 0)
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  refine (hSKc.image hc0).of_isClosed_subset hcl fun x hx => ⟨_, hx, ?_⟩
  exact pt_zero x 0

/-- **The core of Lemma 20.7.3.** For a cap `K` with `A(K) = µ*_I` whose inner corner has height
at most one on `[0, θ]`, `ℓ_top ≤ |F|`. -/
theorem core (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (harea : areaI θ K = muI θ)
    (h71 : ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1) :
    topLen K ≤ (volume (floorSet θ K)).toReal := by
  set F := floorSet θ K with hF_def
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hcθ : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hSKc : IsCompact (K \ nicheI θ K) := hK.isCompact.diff (isOpen_nicheI θ K)
  obtain ⟨kmax, hkm, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (show Continuous fun k : ℝ² => |k 0| by fun_prop).continuousOn
  set R := |kmax 0| with hR_def
  have hR : ∀ k ∈ K, |k 0| ≤ R := fun k hk => hmax hk
  have hR0 : 0 ≤ R := abs_nonneg _
  have hFc : IsCompact F := isCompact_floorSet hK
  have hFfin : volume F ≠ ⊤ := hFc.measure_lt_top.ne
  set w := (volume F).toReal with hw
  rcases le_or_gt (topLen K) 0 with hℓ | hℓ
  · exact hℓ.trans ENNReal.toReal_nonneg
  have hmain : ∀ η, 0 < η → η < topLen K / 2 → topLen K - 2 * η ≤ w := by
    intro η hη hηℓ
    set H := (2 * R + η) / η with hH
    set C := (6 * R + 4 + η) / (η * sin θ) with hC
    have hH0 : 0 ≤ H := by positivity
    have hC0 : 0 ≤ C := by positivity
    have hδstep : ∀ δ, 0 < δ → δ ≤ η →
        topLen K - 2 * η ≤ (volume (cthickening δ F)).toReal + 2 * (δ * H) := by
      intro δ hδ hδη
      obtain ⟨c, hc0, hc⟩ := floor_near hSKc (fun z hz => (hK.subset hz.1).1) hδ
      set m := (volume (cthickening δ F)).toReal with hm
      have hmfin : volume (cthickening δ F) ≠ ⊤ := hFc.isBounded.cthickening.measure_lt_top.ne
      have h2R : 0 < 2 * R + η := by positivity
      set ε₀ := min (min 1 (η * -cos θ)) (min (η / (2 * R + η)) (min (c * η / (2 * R + η)) c))
        with hε₀
      have hε₀0 : 0 < ε₀ :=
        lt_min (lt_min one_pos (mul_pos hη (neg_pos.2 hcθ)))
          (lt_min (div_pos hη h2R) (lt_min (div_pos (mul_pos hc0 hη) h2R) hc0))
      have hεstep : ∀ ε ∈ Ioo 0 ε₀, topLen K - 2 * η ≤ m + 2 * ((δ + C * ε) * H) := by
        rintro ε ⟨hε0, hεlt⟩
        have hε1 : ε ≤ 1 := hεlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have hεc : ε ≤ η * -cos θ := hεlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have hεs : (2 * R + η) * ε ≤ η := by
          have : ε ≤ η / (2 * R + η) :=
            hεlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          rw [le_div_iff₀ h2R] at this; linarith
        have hεcη : (2 * R + η) * ε ≤ c * η := by
          have : ε ≤ c * η / (2 * R + η) :=
            hεlt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          rw [le_div_iff₀ h2R] at this; linarith
        have hεc' : ε ≤ c :=
          hεlt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hsurv : ∀ d ∈ layer K η ε, d ∉ nicheI θ (raised K η ε) := fun d hd =>
          layer_survives h0 hθπ hK h71 hR hR0 hη hε0 hεs hd
        have hX : volume (kept θ K η ε) ≤ volume (K \ nicheI θ K) := by
          have := volume_kept_le (η := η) (ε := ε) (by linarith [pi_pos]) hθπ hK hε0.le
          rw [← harea] at this
          exact this
        have hkey := key_ineq hK hX hε1 hsurv
        rw [volume_upper] at hkey
        have hlow : volume (K \ nicheI θ K ∩ {z | z 1 < ε}) ≤
            ENNReal.ofReal m * ENNReal.ofReal ε := by
          calc volume (K \ nicheI θ K ∩ {z | z 1 < ε})
              ≤ volume (L2021.rect (cthickening δ F) (Ico 0 ε)) := by
                refine measure_mono fun z ⟨hz, hz1⟩ => ⟨?_, (hK.subset hz.1).1, hz1⟩
                obtain ⟨x, hxF, hxd⟩ := hc z hz (lt_of_lt_of_le hz1 hεc')
                exact mem_cthickening_of_dist_le (z 0) x δ F hxF
                  (by rw [Real.dist_eq]; exact hxd.le)
            _ = ENNReal.ofReal m * ENNReal.ofReal ε := by
                rw [L2021.volume_rect, Real.volume_Ico, sub_zero, hm,
                  ENNReal.ofReal_toReal hmfin]
        have hlost := volume_lost_le h0 hθπ hK hR hR0 hη hε0 hεc hδ hδη hc hεcη
        have htot := hkey.trans (add_le_add hlow hlost)
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
        have : (topLen K - 2 * η) * ε ≤ (m + 2 * ((δ + C * ε) * H)) * ε := by
          have e : (m + 2 * ((δ + C * ε) * H)) * ε = m * ε + 2 * ((δ + C * ε) * (H * ε)) := by
            ring
          rw [e]; exact htot
        exact le_of_mul_le_mul_right this hε0
      -- let `ε ↓ 0`
      have ht : Tendsto (fun ε => m + 2 * ((δ + C * ε) * H)) (𝓝[>] 0)
          (𝓝 (m + 2 * ((δ + C * 0) * H))) :=
        ((by fun_prop : Continuous fun ε : ℝ => m + 2 * ((δ + C * ε) * H)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have := ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT hε₀0) hεstep)
      rwa [mul_zero, add_zero] at this
    -- let `δ ↓ 0`
    have ht : Tendsto (fun δ => (volume (cthickening δ F)).toReal + 2 * (δ * H)) (𝓝[>] 0)
        (𝓝 (w + 2 * (0 * H))) := by
      refine Tendsto.add ?_ ?_
      · exact ((ENNReal.tendsto_toReal hFfin).comp
          (tendsto_measure_cthickening_of_isCompact hFc)).mono_left nhdsWithin_le_nhds
      · exact ((by fun_prop : Continuous fun δ : ℝ => 2 * (δ * H)).tendsto 0).mono_left
          nhdsWithin_le_nhds
    have := ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT hη) fun δ hδ =>
      hδstep δ hδ.1 hδ.2.le)
    rwa [zero_mul, mul_zero, add_zero] at this
  -- let `η ↓ 0`
  have ht : Tendsto (fun η => topLen K - 2 * η) (𝓝[>] 0) (𝓝 (topLen K - 2 * 0)) :=
    ((by fun_prop : Continuous fun η : ℝ => topLen K - 2 * η).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hℓ)) fun η hη =>
    hmain η hη.1 hη.2)
  rwa [mul_zero, sub_zero] at this

end L2073

/-- **Lemma 20.7.3** (The top edge is not longer than the surviving floor):
`ℓ_top ≤ H¹(S_K ∩ {z₂ = 0})`, where `S_K = K ∖ N(K)`. -/
theorem lem2073 : Lem2073 := by
  intro θ h0 hθc K S hU _
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hK := hU.cap
  rw [L2073.hausdorff_floor,
    ENNReal.ofReal_le_iff_le_toReal (L2073.isCompact_floorSet hK).measure_lt_top.ne]
  exact L2073.core h0 hθπ hK hU.area (C2071.lem2071 θ h0 hθc K S hU)

end AngledSofa.Obtuse.PatternI.C2076
