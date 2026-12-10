import SofaProof.Paper.Ch06_L651
import SofaProof.Paper.Ch06_L652
import SofaProof.Acute.PolyMax

/-!
# Lemma 6.5.3 (balancing step), as printed

Lemma 6.5.3: let `K ∈ K_Θ`, `h = h_K`, `φ ∈ Θ⋄` and `h⁺ = h + η 1_{φ}`. Then
`A_Θ(h⁺) = A_Θ(K) + (σ_K({φ}) − τ_K(φ)) η + O_{K,Θ}(η²)`. If moreover `σ_K({φ}) > 0` and
`η > 0` is small, then `C_Θ(h⁺)` is a cap translate.

* `areaH_push_expansion`: the expansion for every `h : ℝ → ℝ` (graph form, `σ − τ =
  sigmaHθ − tauHθ`), with one constant for all `η ∈ ℝ`.
* `lemma653_expansion`: the printed form, with `A_Θ(K) = polyAreaθ` and the defect
  `σ_K({φ}) − τ_K(φ) = defectθ` (`defectθ_eq_sigmaH_sub_tauH`, Section 6.5.1 file).
* `exists_capTranslate_pushθ`, `lemma653_capTranslate`: `C_Θ(h⁺)` is a cap translate
  (`IsCapTranslateθ`, from the Lemma 6.5.2 file) for small `η > 0`, assuming only
  `σ_K({φ}) > 0`.
* `lemma653`: both parts.

Proof of the expansion. For fixed `x`, the integrand of `A_Θ(h + η 1_{φ})` is a continuous
selection of affine functions of `η`, so it is affine on every interval free of ties
(`l653_eqOn_of_selection`, `l653_max_zero_cases`). The ties with `|η'| ≤ |η|` occur only for `x`
in the set `pushBadθ`: the finite tie set, plus `x` where a line `ℓ_{s, h(s) − k}`, `s ≠ φ`, comes
within `|η| / sin φ` of a line `ℓ_{φ, h(φ) − k'}`. Its length is `O(|η|)` because the slopes
differ (`l653_volume_pushBad_le`). Off it, the integrand equals its first-order expansion
(`l653_areaIntegrand_push_eq`); on it, the error is `O(|η|)`. Integrating gives `O(η²)`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- A continuous selection of finitely many affine functions is a single one of them on any
preconnected set that avoids the tie set. -/
theorem l653_eqOn_of_selection {ι : Type*} {S : Finset ι} {a b : ι → ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hsel : ∀ x, ∃ i ∈ S, x ∈ activeSet g a b i) {I : Set ℝ}
    (hI : IsPreconnected I) (hT : ∀ x ∈ I, x ∉ tieSet S a b) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {i : ι}
    (hi : i ∈ S) (hxi : x₀ ∈ activeSet g a b i) : ∀ x ∈ I, g x = a i + b i * x := by
  classical
  set U := activeSet g a b i
  set V := ⋃ j ∈ S.erase i, activeSet g a b j
  have hU : IsClosed U := isClosed_activeSet hg i
  have hV : IsClosed V := isClosed_biUnion_finset fun j _ => isClosed_activeSet hg j
  have hcov : I ⊆ U ∪ V := by
    intro x _
    obtain ⟨j, hj, hxj⟩ := hsel x
    by_cases hji : j = i
    · subst hji; exact Or.inl hxj
    · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hxj⟩)
  have hdisj : I ∩ (U ∩ V) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx hxu hxv
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxv
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
    exact hji (eq_of_mem_activeSet (hT x hx) hjS hi hxj hxu)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hI U V hU hV hcov hdisj with h | h
  · exact fun x hx => h hx
  · exfalso
    have : x₀ ∈ I ∩ (U ∩ V) := ⟨hx₀, hxi, h hx₀⟩
    rw [hdisj] at this
    exact this

/-- On a preconnected set where `D` does not vanish, `max D 0` is `D` throughout or `0`
throughout. -/
theorem l653_max_zero_cases {D : ℝ → ℝ} (hD : Continuous D) {I : Set ℝ} (hI : IsPreconnected I)
    (hne : ∀ ε ∈ I, D ε ≠ 0) {ε₀ : ℝ} (h0 : ε₀ ∈ I) :
    (∀ ε ∈ I, max (D ε) 0 = D ε) ∨ (∀ ε ∈ I, max (D ε) 0 = 0) := by
  rcases lt_or_gt_of_ne (hne ε₀ h0) with hneg | hpos
  · right
    intro ε hε
    refine max_eq_right (not_lt.1 fun hlt => ?_)
    obtain ⟨y, hy, hy0⟩ := hI.intermediate_value h0 hε hD.continuousOn ⟨hneg.le, hlt.le⟩
    exact hne y hy hy0
  · left
    intro ε hε
    refine max_eq_left (not_lt.1 fun hlt => ?_)
    obtain ⟨y, hy, hy0⟩ := hI.intermediate_value hε h0 hD.continuousOn ⟨hlt.le, hpos.le⟩
    exact hne y hy hy0

/-- The set `{x | |α + β x| ≤ r}` has length `2r/|β|`. -/
theorem l653_volume_abs_affine_le {α β r : ℝ} (hβ : β ≠ 0) :
    volume {x : ℝ | |α + β * x| ≤ r} ≤ ENNReal.ofReal (2 * r / |β|) := by
  have hβ' : 0 < |β| := abs_pos.2 hβ
  have hsub : {x : ℝ | |α + β * x| ≤ r} ⊆ Icc (-α / β - r / |β|) (-α / β + r / |β|) := by
    intro x hx
    have e : |α + β * x| = |β| * |x - -α / β| := by
      rw [← abs_mul]
      congr 1
      field_simp
      ring
    have hx' : |x - -α / β| ≤ r / |β| := by
      rw [le_div_iff₀ hβ', mul_comm, ← e]
      exact hx
    rw [abs_le] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  calc volume {x : ℝ | |α + β * x| ≤ r} ≤ volume (Icc (-α / β - r / |β|) (-α / β + r / |β|)) :=
        measure_mono hsub
    _ = ENNReal.ofReal (2 * r / |β|) := by
        rw [Real.volume_Icc]
        congr 1
        ring

variable {θ ω : ℝ} {Θ : Finset ℝ}

variable (θ ω Θ) in
/-- The index set of the "near-crossing" strips of the pushed line `ℓ_t`. -/
def pushIdxθ (t : ℝ) : Finset ((ℝ × ℕ) × ℕ) :=
  ((diamondθFin θ ω Θ).erase t ×ˢ ({0, 1} : Finset ℕ)) ×ˢ ({0, 1} : Finset ℕ)

variable (θ ω Θ) in
/-- The points `x` where pushing the `t`-line by at most `|η|` can change the combinatorics of
the integrand: the tie set, and the points where a line `ℓ_{s, h(s) − k}` (`s ≠ t`) is within
`|η| / sin t` of a line `ℓ_{t, h(t) − k'}`. -/
def pushBadθ (h : ℝ → ℝ) (t η : ℝ) : Set ℝ :=
  tieAllθ θ ω Θ h ∪ ⋃ q ∈ pushIdxθ θ ω Θ t,
    {x | |lineFn q.1.1 (h q.1.1 - q.1.2) x - lineFn t (h t - q.2) x| ≤ |η| / sin t}

section Expansion

variable (hP : PolySetupθ θ ω Θ) {h : ℝ → ℝ} {t : ℝ}
include hP

omit hP in
theorem l653_mem_pushIdx {s : ℝ} {k k' : ℕ} (hs : s ∈ diamondθFin θ ω Θ) (hst : s ≠ t)
    (hk : k ≤ 1) (hk' : k' ≤ 1) : ((s, k), k') ∈ pushIdxθ θ ω Θ t := by
  simp only [pushIdxθ, Finset.mem_product, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨⟨⟨hst, hs⟩, by omega⟩, by omega⟩

omit hP in
/-- Off the bad set, no `ε` with `|ε| ≤ |η|` is a tie of the pushed family. -/
theorem l653_not_mem_tieSet {η x : ℝ} (hx : x ∉ pushBadθ θ ω Θ h t η) {ε : ℝ}
    (hε : ε ∈ Icc (-|η|) |η|) (hsin : 0 < sin t) :
    ε ∉ tieSet (famSθ θ ω Θ) (epsA h x) (epsB t) := by
  rintro ⟨⟨s, k⟩, hq, ⟨s', k'⟩, hq', hne, heq⟩
  rw [mem_famSθ] at hq hq'
  have hεabs : |ε| ≤ |η| := abs_le.2 hε
  have htie : epsA h x (s, k) = epsA h x (s', k') → False := by
    intro he
    apply hx
    refine Or.inl ⟨(s, k), mem_famSθ.2 hq, (s', k'), mem_famSθ.2 hq', hne, ?_⟩
    rw [famA_add_famB, famA_add_famB]
    exact he
  simp only [epsB, epsA] at heq htie
  by_cases hs : s = t <;> by_cases hs' : s' = t
  · subst hs; subst hs'
    simp only [if_true] at heq
    exact htie (by linarith)
  · subst hs
    simp only [if_true, hs', if_false, zero_mul, add_zero] at heq
    apply hx
    refine Or.inr (mem_iUnion₂.2 ⟨((s', k'), k), l653_mem_pushIdx hq'.1 hs' hq'.2 hq.2, ?_⟩)
    show |lineFn s' (h s' - k') x - lineFn s (h s - k) x| ≤ |η| / s.sin
    rw [← heq, show lineFn s (h s - k) x + (sin s)⁻¹ * ε - lineFn s (h s - k) x =
      ε / sin s by field_simp; ring, abs_div, abs_of_pos hsin]
    exact div_le_div_of_nonneg_right hεabs hsin.le
  · subst hs'
    simp only [if_true, hs, if_false, zero_mul, add_zero] at heq
    apply hx
    refine Or.inr (mem_iUnion₂.2 ⟨((s, k), k'), l653_mem_pushIdx hq.1 hs hq.2 hq'.2, ?_⟩)
    show |lineFn s (h s - k) x - lineFn s' (h s' - k') x| ≤ |η| / s'.sin
    rw [heq, show lineFn s' (h s' - k') x + (sin s')⁻¹ * ε - lineFn s' (h s' - k') x =
      ε / sin s' by field_simp; ring, abs_div, abs_of_pos hsin]
    exact div_le_div_of_nonneg_right hεabs hsin.le
  · simp only [hs, hs', if_false, zero_mul, add_zero] at heq
    exact htie heq

/-- Off the bad set, the area integrand is affine in the push on `[−|η|, |η|]`, so it equals its
first-order expansion at `η`. -/
theorem l653_areaIntegrand_push_eq (ht : t ∈ diamondθFin θ ω Θ) {η x : ℝ}
    (hx : x ∉ pushBadθ θ ω Θ h t η) :
    areaIntegrandθ θ ω Θ hP.nonempty (pushH h t η) x =
      areaIntegrandθ θ ω Θ hP.nonempty h x + η * dIntegrandθ θ ω Θ hP.nonempty h t x := by
  have hsin := hP.sin_pos ht
  set I := Icc (-|η|) |η| with hI
  have hIc : IsPreconnected I := isPreconnected_Icc
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith [abs_nonneg η], abs_nonneg η⟩
  have hηI : η ∈ I := ⟨neg_abs_le η, le_abs_self η⟩
  have hT : ∀ ε ∈ I, ε ∉ tieSet (famSθ θ ω Θ) (epsA h x) (epsB t) :=
    fun ε hε => l653_not_mem_tieSet hx hε hsin
  -- each graph is one affine function of `ε` on `I`
  have haff : ∀ g : ℝ → ℝ, Continuous g →
      (∀ ε, ∃ q ∈ famSθ θ ω Θ, ε ∈ activeSet g (epsA h x) (epsB t) q) →
      ∃ c₀ c₁ : ℝ, ∀ ε ∈ I, g ε = c₀ + c₁ * ε := by
    intro g hg hsel
    obtain ⟨q, hq, hq0⟩ := hsel 0
    exact ⟨_, _, l653_eqOn_of_selection hg hsel hIc hT h0I hq hq0⟩
  obtain ⟨u₀, u₁, hU⟩ := haff _ (continuous_roofU_pushθ h t x) (selUθ h t x)
  obtain ⟨f₀, f₁, hF⟩ := haff _ (continuous_floorF_pushθ h t x) (selFθ (Θ := Θ) h t x)
  obtain ⟨r₀, r₁, hR⟩ := haff _ (continuous_roofR_pushθ (θ := θ) hP.nonempty h t x)
    (selRθ hP h t x)
  -- the graphs do not cross the floor on `I`
  have hUF : ∀ ε ∈ I, roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x ≠ 0 := by
    intro ε hε he
    obtain ⟨s, hs, hse⟩ := roofU_memθ (θ := θ) (ω := ω) (Θ := Θ) (pushH h t ε) x
    obtain ⟨s', hs', hs'e⟩ := floorF_memθ (θ := θ) (ω := ω) (pushH h t ε) x
    have e1 := lineFn_pushH_eq h t ε x s 0
    have e2 := lineFn_pushH_eq h t ε x s' 1
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one] at e1 e2
    refine hT ε hε ⟨(s, 0), mem_famSθ.2 ⟨hs, Nat.zero_le _⟩, (s', 1),
      mem_famSθ.2 ⟨mem_diamondθFin_of_fan hs', le_rfl⟩, by simp, ?_⟩
    rw [← e1, ← e2, ← hse, ← hs'e]
    linarith
  have hRF : ∀ ε ∈ I,
      roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x ≠ 0 := by
    intro ε hε he
    obtain ⟨r, hr, hrf, hre⟩ := roofR_mem'θ hP (pushH h t ε) x
    obtain ⟨s', hs', hs'e⟩ := floorF_memθ (θ := θ) (ω := ω) (pushH h t ε) x
    have e1 := lineFn_pushH_eq h t ε x r 1
    have e2 := lineFn_pushH_eq h t ε x s' 1
    simp only [Nat.cast_one] at e1 e2
    refine hT ε hε ⟨(r, 1), mem_famSθ.2 ⟨hr, le_rfl⟩, (s', 1),
      mem_famSθ.2 ⟨mem_diamondθFin_of_fan hs', le_rfl⟩, ?_, ?_⟩
    · intro hrs
      exact hrf ((Prod.mk.inj hrs).1 ▸ hs')
    · rw [← e1, ← e2, ← hre, ← hs'e]
      linarith
  have hcUF : Continuous fun ε =>
      roofUθ θ ω Θ (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x :=
    (continuous_roofU_pushθ h t x).sub (continuous_floorF_pushθ h t x)
  have hcRF : Continuous fun ε =>
      roofRθ θ Θ hP.nonempty (pushH h t ε) x - floorFθ θ ω (pushH h t ε) x :=
    (continuous_roofR_pushθ hP.nonempty h t x).sub (continuous_floorF_pushθ h t x)
  have hA : ∃ c₀ c₁ : ℝ, ∀ ε ∈ I, max (roofUθ θ ω Θ (pushH h t ε) x -
      floorFθ θ ω (pushH h t ε) x) 0 = c₀ + c₁ * ε := by
    rcases l653_max_zero_cases hcUF hIc hUF h0I with hc | hc
    · exact ⟨u₀ - f₀, u₁ - f₁, fun ε hε => by rw [hc ε hε, hU ε hε, hF ε hε]; ring⟩
    · exact ⟨0, 0, fun ε hε => by rw [hc ε hε]; ring⟩
  have hB : ∃ c₀ c₁ : ℝ, ∀ ε ∈ I, max (roofRθ θ Θ hP.nonempty (pushH h t ε) x -
      floorFθ θ ω (pushH h t ε) x) 0 = c₀ + c₁ * ε := by
    rcases l653_max_zero_cases hcRF hIc hRF h0I with hc | hc
    · exact ⟨r₀ - f₀, r₁ - f₁, fun ε hε => by rw [hc ε hε, hR ε hε, hF ε hε]; ring⟩
    · exact ⟨0, 0, fun ε hε => by rw [hc ε hε]; ring⟩
  obtain ⟨a₀, a₁, ha⟩ := hA
  obtain ⟨b₀, b₁, hb⟩ := hB
  have hg : ∀ ε ∈ I, areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x =
      (a₀ - b₀) + (a₁ - b₁) * ε := fun ε hε => by
    simp only [areaIntegrandθ]
    rw [ha ε hε, hb ε hε]
    ring
  have hg0 := hg 0 h0I
  rw [pushH_zero] at hg0
  rw [hg η hηI, hg0]
  rcases eq_or_ne η 0 with hη | hη
  · subst hη; ring
  -- the slope is the derivative at `0`
  have hxT : x ∉ tieAllθ θ ω Θ h := fun hxT => hx (Or.inl hxT)
  have hd := hasDerivAt_areaIntegrand_pushθ hP ht hxT
  have hnhds : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by simpa using hη) (abs_pos.2 hη)
  have hd' : HasDerivAt (fun ε => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t ε) x)
      (a₁ - b₁) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => (a₀ - b₀) + (a₁ - b₁) * ε) (a₁ - b₁) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (a₁ - b₁)).const_add (a₀ - b₀)
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hg)
  rw [hd.unique hd']
  ring

theorem l653_abs_dIntegrand_le (ht : t ∈ diamondθFin θ ω Θ) (x : ℝ) :
    |dIntegrandθ θ ω Θ hP.nonempty h t x| ≤ 4 / sin t := by
  classical
  have hsin := hP.sin_pos ht
  have hc : 0 ≤ (sin t)⁻¹ := inv_nonneg.2 hsin.le
  have hb : ∀ S : Set ℝ, 0 ≤ S.indicator (fun _ => (sin t)⁻¹) x ∧
      S.indicator (fun _ => (sin t)⁻¹) x ≤ (sin t)⁻¹ := by
    intro S
    by_cases hx : x ∈ S <;> simp [hx, hc]
  rw [dIntegrand_eqθ hP]
  dsimp only
  obtain ⟨a1, a2⟩ := hb (actUθ θ ω Θ h t ∩ posUθ θ ω Θ h)
  obtain ⟨b1, b2⟩ := hb (actFθ θ ω h t ∩ posUθ θ ω Θ h)
  obtain ⟨c1, c2⟩ := hb (actRθ θ Θ hP.nonempty h t ∩ posRθ θ ω Θ hP.nonempty h)
  obtain ⟨d1, d2⟩ := hb (actFθ θ ω h t ∩ posRθ θ ω Θ hP.nonempty h)
  rw [abs_le, show 4 / sin t = 4 * (sin t)⁻¹ by ring]
  constructor <;> linarith

/-- The bad set has length `O(|η|)`. -/
theorem l653_volume_pushBad_le (ht : t ∈ diamondθFin θ ω Θ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ η, volume (pushBadθ θ ω Θ h t η) ≤ ENNReal.ofReal (N * |η|) := by
  have hsin := hP.sin_pos ht
  set w : (ℝ × ℕ) × ℕ → ℝ := fun q => 2 / sin t / |cos t / sin t - cos q.1.1 / sin q.1.1|
    with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by positivity
  refine ⟨∑ q ∈ pushIdxθ θ ω Θ t, w q, Finset.sum_nonneg fun q _ => hw0 q, fun η => ?_⟩
  have hpiece : ∀ q ∈ pushIdxθ θ ω Θ t,
      volume {x | |lineFn q.1.1 (h q.1.1 - q.1.2) x - lineFn t (h t - q.2) x| ≤ |η| / sin t} ≤
        ENNReal.ofReal (w q * |η|) := by
    rintro ⟨⟨s, k⟩, k'⟩ hq
    simp only [pushIdxθ, Finset.mem_product, Finset.mem_erase] at hq
    obtain ⟨⟨⟨hst, hs⟩, -⟩, -⟩ := hq
    have hβ : cos t / sin t - cos s / sin s ≠ 0 := by
      intro h0
      exact hst (hP.cot_injOn hs ht (by simp only; linarith))
    have e : {x | |lineFn s (h s - k) x - lineFn t (h t - k') x| ≤ |η| / sin t} =
        {x : ℝ | |((h s - k) / sin s - (h t - k') / sin t) +
          (cos t / sin t - cos s / sin s) * x| ≤ |η| / sin t} := by
      ext x
      simp only [mem_ofPred_eq, lineFn]
      ring_nf
    rw [e]
    refine (l653_volume_abs_affine_le hβ).trans (le_of_eq ?_)
    congr 1
    simp only [hw]
    ring
  calc volume (pushBadθ θ ω Θ h t η)
      ≤ volume (tieAllθ θ ω Θ h) + volume (⋃ q ∈ pushIdxθ θ ω Θ t,
          {x | |lineFn q.1.1 (h q.1.1 - q.1.2) x - lineFn t (h t - q.2) x| ≤ |η| / sin t}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ q ∈ pushIdxθ θ ω Θ t, ENNReal.ofReal (w q * |η|) := by
        rw [volume_tieAllθ hP h]
        gcongr
        exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hpiece)
    _ = ENNReal.ofReal ((∑ q ∈ pushIdxθ θ ω Θ t, w q) * |η|) := by
        rw [zero_add, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun q _ =>
          mul_nonneg (hw0 q) (abs_nonneg η)]

/-- **Lemma 6.5.3**, first variation with the printed `O(η²)` error, for every `h ∈ H_Θ`:
`A_Θ(h + η 1_{t}) = A_Θ(h) + (σ − τ) η + O(η²)`, where `σ − τ = sigmaHθ − tauHθ` is the
derivative of `hasDerivAt_areaH_pushθ`. The constant is uniform in `η ∈ ℝ`. -/
theorem areaH_push_expansion (h : ℝ → ℝ) (ht : t ∈ diamondθFin θ ω Θ) :
    ∃ C : ℝ, ∀ η : ℝ, |areaHθ θ ω Θ hP.nonempty (pushH h t η) - areaHθ θ ω Θ hP.nonempty h -
      (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * η| ≤ C * η ^ 2 := by
  have hsin := hP.sin_pos ht
  obtain ⟨N, hN0, hN⟩ := l653_volume_pushBad_le hP (h := h) ht
  refine ⟨8 / sin t * N, fun η => ?_⟩
  set g : ℝ → ℝ := fun x => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t η) x -
    areaIntegrandθ θ ω Θ hP.nonempty h x - η * dIntegrandθ θ ω Θ hP.nonempty h t x with hg
  have hi1 : Integrable (areaIntegrandθ θ ω Θ hP.nonempty (pushH h t η)) :=
    (integrable_posPart_Uθ hP _).sub (integrable_posPart_Rθ hP _)
  have hi0 : Integrable (areaIntegrandθ θ ω Θ hP.nonempty h) :=
    (integrable_posPart_Uθ hP _).sub (integrable_posPart_Rθ hP _)
  have hid := l651_integrable_dIntegrand hP h t
  have he : areaHθ θ ω Θ hP.nonempty (pushH h t η) - areaHθ θ ω Θ hP.nonempty h -
      (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * η = ∫ x, g x := by
    have i12 : Integrable fun x => areaIntegrandθ θ ω Θ hP.nonempty (pushH h t η) x -
        areaIntegrandθ θ ω Θ hP.nonempty h x := hi1.sub hi0
    have i3 : Integrable fun x => η * dIntegrandθ θ ω Θ hP.nonempty h t x := hid.const_mul η
    rw [hg, integral_sub i12 i3, integral_sub hi1 hi0, integral_const_mul,
      integral_dIntegrandθ hP]
    simp only [areaHθ]
    ring
  set B := pushBadθ θ ω Θ h t η with hBdef
  have hBm : MeasurableSet B :=
    (tieAll_finiteθ hP h).measurableSet.union (Finset.measurableSet_biUnion _ fun q _ =>
      (isClosed_le ((continuous_lineFn _ _).sub (continuous_lineFn _ _)).abs
        continuous_const).measurableSet)
  have hBf : volume B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN η)
  have hpt : ∀ x, ‖g x‖ ≤ B.indicator (fun _ => 8 / sin t * |η|) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Real.norm_eq_abs, hg]
      have h1 := abs_areaIntegrand_push_subθ hP h ht η 0 x
      rw [pushH_zero, sub_zero] at h1
      have h2 := l653_abs_dIntegrand_le hP (h := h) ht x
      have h3 : |η * dIntegrandθ θ ω Θ hP.nonempty h t x| ≤ |η| * (4 / sin t) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg η)
      calc _ ≤ |areaIntegrandθ θ ω Θ hP.nonempty (pushH h t η) x -
            areaIntegrandθ θ ω Θ hP.nonempty h x| + |η * dIntegrandθ θ ω Θ hP.nonempty h t x| :=
            abs_sub _ _
        _ ≤ 4 / sin t * |η| + |η| * (4 / sin t) := add_le_add h1 h3
        _ = 8 / sin t * |η| := by ring
    · rw [indicator_of_notMem hx, hg]
      simp only
      rw [l653_areaIntegrand_push_eq hP ht hx]
      simp
  have hbint : Integrable (B.indicator fun _ => 8 / sin t * |η|) :=
    (integrableOn_const hBf).integrable_indicator hBm
  have hle := norm_integral_le_of_norm_le hbint (Eventually.of_forall hpt)
  rw [integral_indicator_const _ hBm, smul_eq_mul] at hle
  have hvol : volume.real B ≤ N * |η| := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hN η)
  rw [he, ← Real.norm_eq_abs]
  calc ‖∫ x, g x‖ ≤ volume.real B * (8 / sin t * |η|) := hle
    _ ≤ N * |η| * (8 / sin t * |η|) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = 8 / sin t * N * η ^ 2 := by rw [← sq_abs η]; ring

end Expansion

section CapTranslate

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- **Lemma 6.5.3**, second part, as printed: if `σ_K({t}) > 0`, then for small `η > 0` the
polygon `C_Θ(h_K + η 1_{t})` is a cap translate. No hypothesis `C ∈ K` is needed: for `ω < θ`
every cap contains `C` (`topC_mem`, Lemma 5.3.2(b)), and for `ω = θ` there is one fixed strip.
The proof is that of `exists_isPolyCap_pushθ`, which it refines. -/
theorem exists_capTranslate_pushθ (hK : IsPolyCapθ θ ω Θ K) {t : ℝ}
    (ht : t ∈ diamondθFin θ ω Θ) (hσ : 0 < sigmaHθ θ ω Θ (supportFn K) t) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ K₀ : Set ℝ², ∃ w : ℝ², IsPolyCapθ θ ω Θ K₀ ∧
      capHθ θ ω Θ (pushH (supportFn K) t ε) = (fun p => p + w) '' K₀ := by
  set h := supportFn K with hh
  have hset := hP.setup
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
    · have hC := topC_mem hset hK.1 hlt
      exact lt_min (inner_cornerR_u_al_pos hset hlt hK.1 hC) (cornerL_one_pos hset hlt hK.1 hC)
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
    · by_cases hlt : ω < θ
      · have hC := topC_mem hset hK.1 hlt
        refine ⟨topC θ ω, mem_capH_pushθ hP hK hε0.le hC fun htf => ?_, ?_⟩
        · rcases mem_fanθFin.1 htf with ht' | ht' <;> rw [ht']
          · rw [inner_topC_u_al hset]; exact hε1
          · rw [inner_topC_pi_div_two]; exact hε1
        · rw [hplus_def, pushH_apply, if_neg hst, add_zero]
          rw [hfan1 s hs]
          rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
          · exact inner_topC_u_al hset
          · exact inner_topC_pi_div_two θ ω
      · -- `ω = θ`: a single fixed normal, so `t ∉ Φ`; use a top point of `K`
        obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty s
        refine ⟨p, mem_capH_pushθ hP hK hε0.le hp fun htf =>
          absurd (hfan2 s hs t htf hst) hlt, ?_⟩
        rw [hplus_def, pushH_apply, if_neg hst, add_zero, hps]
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
  refine ⟨capHθ θ ω Θ h₀, w, hpoly, ?_⟩
  ext q
  constructor
  · intro hq
    exact ⟨q - w, (hmemiff q).2 hq, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact (hmemiff (p + w)).1 (by simpa using hp)

/-- **Lemma 6.5.3**, second part, in the printed form: `σ_K({t}) > 0` (`edgeLength K t > 0`). -/
theorem lemma653_capTranslate (hK : IsPolyCapθ θ ω Θ K) {t : ℝ}
    (ht : t ∈ diamondθFin θ ω Θ) (hσ : 0 < edgeLength K t) :
    ∃ δ > 0, ∀ η ∈ Ioo 0 δ,
      IsCapTranslateθ θ ω Θ (capHθ θ ω Θ (pushH (supportFn K) t η)) := by
  rw [edgeLength_eq_sigmaHθ hP hK ht] at hσ
  obtain ⟨δ, hδ, hcap⟩ := exists_capTranslate_pushθ hP hK ht hσ
  exact ⟨δ, hδ, fun η hη => hcap η hη⟩

/-- **Lemma 6.5.3**, first part, in the printed form: for `K ∈ K_Θ`, `h = h_K` and
`h⁺ = h + η 1_{φ}`, `A_Θ(h⁺) = A_Θ(K) + (σ_K({φ}) − τ_K(φ)) η + O(η²)`; the constant `C`
depends only on `K`, `Θ` and `φ`. -/
theorem lemma653_expansion (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    ∃ C : ℝ, ∀ η : ℝ, |areaHθ θ ω Θ hP.nonempty (pushH (supportFn K) φ η) -
      polyAreaθ θ ω Θ K - defectθ θ ω Θ K φ * η| ≤ C * η ^ 2 := by
  obtain ⟨C, hC⟩ := areaH_push_expansion hP (supportFn K) hφ
  refine ⟨C, fun η => ?_⟩
  rw [polyAreaθ_eq_areaHθ hP hK.1, defectθ_eq_sigmaH_sub_tauH hP hK hφ]
  exact hC η

/-- **Lemma 6.5.3**, as printed (both parts). -/
theorem lemma653 (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    (∃ C : ℝ, ∀ η : ℝ, |areaHθ θ ω Θ hP.nonempty (pushH (supportFn K) φ η) -
      polyAreaθ θ ω Θ K - (edgeLength K φ - tauθ θ ω Θ K φ) * η| ≤ C * η ^ 2) ∧
    (0 < edgeLength K φ → ∃ δ > 0, ∀ η ∈ Ioo 0 δ,
      IsCapTranslateθ θ ω Θ (capHθ θ ω Θ (pushH (supportFn K) φ η))) :=
  ⟨lemma653_expansion hP hK hφ, lemma653_capTranslate hP hK hφ⟩

end CapTranslate

end AngledSofa.Paper
