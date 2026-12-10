import SofaProof.Obtuse.PatternI.C2076Thm2075

/-!
# Theorem 20.2.3 (refined balancing law): the reduction

`thm2023_of` proves Theorem 20.2.3 from three named steps of the printed proof. The rest of
part (a) is proved here.

* `Cap2023` (open): the limit is a cap. "Its surface area measure is supported on `J ∪ {3π/2}` by
  weak convergence, and its top support is one. Thus `K` is a cap by Lemma 2.3.4."
* `Usc2023` (open): `limsup_i A_{n_i}(K_i) ≤ A(K)`. "Each point of any open wedge of `K` belongs
  eventually to a wedge of `K_i` at a nearby dyadic angle. Each point outside `K` is eventually
  outside `K_i`. Integrating the upper limit of the surviving indicators in a common box gives
  `µ*_I ≤ limsup_i A_{n_i}(K_i) ≤ A(K) ≤ µ*_I`."
* `Exp2023` (open): part (b), the exposed law `ExpLaw θ K`, given the conclusions of part (a).
  Its printed proof uses Lemmas 20.2.1 (`Lem2021`), 20.2.2 (`Lem2022`), 7.3.1, 7.1.2 and 7.1.3.

Proved here:

* groundedness: "Each `K_i` is grounded by Lemma 4.2.1, since `µ*_I ≥ M₀ > 1/s > |cot θ|` by
  Corollary 16.6.2 and (15.27), so the limit `K` is grounded as well" (`T2023.grounded_of`);
* `A(K) = µ*_I` from `Usc2023` and Proposition 4.1.3 (`A(K) ≤ µ*_I`).

## Main statements

* `T2023.abs_cot_lt`: `|cot θ| < M₀` for `π/2 < θ ≤ θc`.
* `T2023.polyCap_grounded`, `T2023.grounded_of`.
* `thm2023_of`: **Theorem 20.2.3**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **The limit is a cap** (proof of Theorem 20.2.3(a)). -/
def Cap2023 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², AppSeq2023 θ K → IsCapI θ K

/-- **Upper semicontinuity of the sampled area** (proof of Theorem 20.2.3(a)): for polygon caps
`K_i → K` on refining dyadic meshes, `limsup_i A_{n_i}(K_i) ≤ A(K)`. -/
def Usc2023 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (K : Set ℝ²), StrictMono k →
    (∀ i, IsPolyCapO θ (2 ^ (k i + 2)) (Ks i)) → IsCapI θ K →
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
    limsup (fun i => areaN θ (2 ^ (k i + 2)) (Ks i)) atTop ≤ areaI θ K

/-- **Theorem 20.2.3(b)** (the exposed law), given the conclusions of part (a). -/
def Exp2023 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², AppSeq2023 θ K → IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → ExpLaw θ K

namespace T2023

variable {θ : ℝ}

/-- `|cot θ| < M₀` for `π/2 < θ ≤ θc` ((15.27): `|cos θ| < √3 − 1`, `sin θ > 2/3`,
`M₀ > √(2√3)`). -/
theorem abs_cot_lt (hb : Bounds1527) (h0 : π / 2 < θ) (h1 : θ ≤ θc) :
    |cos θ / sin θ| < Tarea θc := by
  have hπ := T2075.lt_pi hb h1
  have hcθc : θc < π := T2075.lt_pi hb le_rfl
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hcos : -cos θ < √3 - 1 := by
    have := T2075.sin_δ_lt hb h0 h1
    rwa [sin_sub_pi_div_two] at this
  have hsin : sin θc ≤ sin θ := by
    rw [← cos_sub_pi_div_two, ← cos_sub_pi_div_two]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hs23 : 2 / 3 < sin θ := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2]
  have h3 : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3a : 1.732 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h23 : 1.1 < √(2 * √3) := by rw [lt_sqrt (by norm_num)]; nlinarith
  rw [abs_of_neg (div_neg_of_neg_of_pos hc hs), ← neg_div, div_lt_iff₀ hs]
  nlinarith [hb.2.2.1]

/-- Each polygon cap of the sequence is grounded (Lemma 4.2.1). -/
theorem polyCap_grounded (po : ObtuseParameters) (hl : ObtuseLower) (hb : Bounds1527)
    (h0 : π / 2 < θ) (h1 : θ ≤ θc) {n : ℕ} {L : Set ℝ²} (hL : IsCapI θ L)
    (hA : muI θ ≤ areaN θ n L) : IsGrounded L := by
  by_contra hg
  have hπ := T2075.lt_pi hb h1
  have hv := volume_le_of_not_isGrounded hL h0 hπ hg
  have h2 : ENNReal.ofReal (Tarea θc) ≤ ENNReal.ofReal |cos θ / sin θ| :=
    (P2052.tear_le_muI po hl h0 h1).trans (hA.trans ((measure_mono diff_subset).trans hv))
  rw [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h2
  exact absurd h2 (not_le.2 (abs_cot_lt hb h0 h1))

/-- A Hausdorff limit of grounded sets in the strip is grounded. -/
theorem grounded_of_limit {Ks : ℕ → Set ℝ²} {K : Set ℝ²} (hK : IsCapI θ K)
    (hKs : ∀ i, IsCompact (Ks i) ∧ (Ks i).Nonempty) (hg : ∀ i, IsGrounded (Ks i))
    (ht : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0)) : IsGrounded K := by
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  obtain ⟨z, hz, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty hc1.continuousOn
  refine ⟨z, hz, le_antisymm ?_ (hK.subset hz).1⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨i, hi⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨p, hp, hp1⟩ := hg i
  have hfin : Metric.hausdorffEDist (Ks i) K ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hKs i).2 hK.nonempty
      (hKs i).1.isBounded hK.isCompact.isBounded
  obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp hi hfin
  have hcoord : |(p - q) 1| ≤ ‖p - q‖ := by
    have := PiLp.norm_apply_le (p - q) 1
    rwa [Real.norm_eq_abs] at this
  rw [dist_eq_norm] at hpq
  have hzq : z 1 ≤ q 1 := hmin hq
  simp only [PiLp.sub_apply, hp1, zero_sub, abs_neg] at hcoord
  have := le_abs_self (q 1)
  linarith

end T2023

open T2023 in
/-- **Theorem 20.2.3** (refined balancing law) from `Cap2023`, `Usc2023` and `Exp2023`, with
Corollary 16.6.2 (`ObtuseParameters`, `ObtuseLower`) and (15.27). -/
theorem thm2023_of (po : ObtuseParameters) (hl : ObtuseLower) (hb : Bounds1527)
    (hcap : Cap2023) (husc : Usc2023) (hexp : Exp2023) : Thm2023 := by
  intro θ h0 h1 K hseq
  have hπ := T2075.lt_pi hb h1
  have hK := hcap θ h0 h1 K hseq
  obtain ⟨k, Ks, εs, hk, hpoly, ht, hmu, -, -, -⟩ := hseq.seq
  have hg : IsGrounded K :=
    grounded_of_limit hK (fun i => ⟨(hpoly i).1.isCompact, (hpoly i).1.nonempty⟩)
      (fun i => polyCap_grounded po hl hb h0 h1 (hpoly i).1 (hmu i)) ht
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hle : areaI θ K ≤ muI θ := volume_le_muI (sdiff_nicheI_mem_classI hK hs)
  have hge : muI θ ≤ areaI θ K :=
    (le_limsup_of_frequently_le (Frequently.of_forall hmu) (by isBoundedDefault)).trans
      (husc θ h0 h1 k Ks K hk hpoly hK ht)
  have harea := le_antisymm hle hge
  exact ⟨hK, hg, harea, hexp θ h0 h1 K hseq hK hg harea⟩

end AngledSofa.Obtuse.PatternI.C2076
