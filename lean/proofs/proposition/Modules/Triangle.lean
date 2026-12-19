import Gluing

-- Use vectorized amplitudes to represent every admissible coupling, respecting the dual transpose.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
open scoped Kronecker
open DePalmaTrevisan
variable {n k : ℕ} {j l : Type} [Fintype j] [Fintype l]
abbrev Sq (n : ℕ) := M (Fin n)
variable {C : j → Sq n} {D : l → Sq n} {ρ ω τ : Sq n}

theorem bi_psd (C : j → Sq n) : (bi C).PosSemidef := by
  let X : Rect (Fin n × Fin n) j := Matrix.of fun x i => C i x.1 x.2
  exact posSemidef_self_mul_conjTranspose X

theorem plan (hρ : IsState ρ) (hc : gram C = ρ) (ht : gram (dag C) = ω) :
    bi C ∈ couplings ω ρ := by
  refine ⟨⟨bi_psd C,by rw [← left_trace,bi_left,hc,hρ.2]⟩,bi_left C |>.trans hc,?_⟩
  exact (bi_right C).trans (congrArg Matrix.transpose ht)

theorem recover_plan {π : M (Fin n × Fin n)} (hp : π ∈ couplings ω ρ) :
    ∃ C : (Fin n × Fin n) → Sq n, π = bi C ∧ gram C = ρ ∧ gram (dag C) = ω := by
  obtain ⟨C,rfl⟩ := decomp _ hp.1.1
  refine ⟨C,rfl,(bi_left C).symm.trans hp.2.1,?_⟩
  have he := (bi_right C).symm.trans hp.2.2
  exact congrArg Matrix.transpose he

theorem exists_plan (hρ : IsState ρ) (ht : IsState ω) : (couplings ω ρ).Nonempty := by
  refine ⟨ρ ⊗ₖ ωᵀ,⟨?_,?_⟩,?_,?_⟩
  · exact hρ.1.kronecker ht.1.transpose
  · rw [trace_kronecker,trace_transpose,hρ.2,ht.2,one_mul]
  · funext i z
    simp only [kroneckerMap_apply,transpose_apply,← mul_sum]
    change ρ i z * ω.trace = _
    rw [ht.2,mul_one]
  funext i z
  simp only [kroneckerMap_apply,← sum_mul]
  change ρ.trace * ωᵀ i z = _
  rw [hρ.2,one_mul]

theorem kronecker_corr (C : j → Sq n) (X Y : Sq n) (hy : Y.IsHermitian) :
    ((X ⊗ₖ Yᵀ) * bi C).trace = (X * pushM C Y).trace := by
  have h := bi_moment C X Yᵀ hy.transpose
  rw [moment,hy.transpose.eq,transpose_transpose] at h
  exact h

theorem cost_term (C : j → Sq n) (A : Sq n) (ha : A.IsHermitian) :
    let B := A ⊗ₖ 1 - 1 ⊗ₖ Aᵀ
    (B * bi C * B).trace.re =
      (gram C * (A*A)).trace.re + (gram (dag C) * (A*A)).trace.re - 2 * corr C A := by
  have hh : (A*A).IsHermitian := by
    change (A*A)ᴴ = _
    rw [conjTranspose_mul,ha.eq]
  have h1 : (1 : Sq n).IsHermitian := isHermitian_one
  have hB : (A ⊗ₖ 1 - 1 ⊗ₖ Aᵀ) * (A ⊗ₖ 1 - 1 ⊗ₖ Aᵀ) =
      (A*A) ⊗ₖ (1 : Sq n)ᵀ - A ⊗ₖ Aᵀ -
      (A ⊗ₖ Aᵀ - (1 : Sq n) ⊗ₖ (A*A)ᵀ) := by
    simp only [sub_mul,mul_sub,← Matrix.mul_kronecker_mul,mul_one,one_mul,transpose_mul,
      transpose_one]
  dsimp only
  rw [trace_mul_cycle,hB,sub_mul,sub_mul,sub_mul,trace_sub,trace_sub,trace_sub,
    kronecker_corr _ _ _ h1,kronecker_corr _ _ _ ha,kronecker_corr _ _ _ hh,
    push_one,one_mul,tr_push,trace_mul_comm (A*A)]
  simp only [Complex.sub_re,corr]
  ring

end
end AMC

-- Subtract one offset per marginal. A single square-root amplitude attains twice the offset for self transport.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
open scoped Kronecker
open DePalmaTrevisan
variable {n k : ℕ} {j l : Type} [Fintype j] [Fintype l]
variable {C : j → Sq n} {D : l → Sq n} {ρ ω τ : Sq n}

variable {A : Fin k → Sq n}

def offset (s : Root ρ) (A : Fin k → Sq n) :=
  ∑ i, (ρ * (A i * A i)).trace.re - ∑ i, sqM (place s (A i))

theorem split_cost (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω)
    (hc : gram C = ρ) (ht : gram (dag C) = ω) :
    cost A (bi C) = offset s A + offset t A + ∑ i, adjust s t C (A i) := by
  have he : cost A (bi C) = ∑ i, ((ρ * (A i*A i)).trace.re +
      (ω * (A i*A i)).trace.re - 2*corr C (A i)) := by
    unfold cost
    apply sum_congr rfl
    intro i _
    exact (cost_term C _ (ha i)).trans (by rw [hc,ht])
  rw [he]
  simp only [offset,adjust,sum_sub_distrib,sum_add_distrib]
  ring

theorem cost_lower (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω)
    {π : M (Fin n × Fin n)} (hp : π ∈ couplings ω ρ) :
    offset s A + offset t A ≤ cost A π := by
  obtain ⟨C,rfl,hc,ht⟩ := recover_plan hp
  rw [split_cost ha s t hc ht]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => adjust_nonneg s t hc ht (ha i))

theorem below_cost (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω)
    {π : M (Fin n × Fin n)} (hp : π ∈ couplings ω ρ) :
    squaredDistance A ω ρ ≤ cost A π := by
  apply csInf_le _ (Set.mem_image_of_mem _ hp)
  refine ⟨offset s A + offset t A,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact cost_lower ha s t hu

theorem lower_sq (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω)
    (hr : IsState ρ) (hw : IsState ω) :
    offset s A + offset t A ≤ squaredDistance A ω ρ := by
  apply le_csInf ((exists_plan hr hw).image _)
  rintro _ ⟨u,hu,rfl⟩
  exact cost_lower ha s t hu

def canonical (s : Root ρ) (_ : Unit) := s.S

theorem identity_corr (s : Root ρ) (X : Sq n) (hx : X.IsHermitian) :
    corr (canonical s) X = sqM (place s X) := by
  rw [corr,sqM,place_h s hx]
  have he : pushM (canonical s) X = s.S * X * s.S := by
    unfold pushM canonical
    rw [Fintype.sum_unique,s.hs]
  rw [he,place,← Matrix.mul_assoc _ (s.W*X),trace_mul_comm _ s.W]
  simp only [Root.S,Matrix.mul_assoc]
  conv_rhs => rw [trace_mul_comm s.W]
  simp only [Matrix.mul_assoc]
  conv_rhs => rw [trace_mul_comm s.W]
  simp only [Matrix.mul_assoc]

theorem self_sq (ha : ∀ i, (A i).IsHermitian) (s : Root ρ)
    (hr : IsState ρ) : squaredDistance A ρ ρ = offset s A + offset s A := by
  apply le_antisymm _ (lower_sq ha s s hr hr)
  have h : gram (canonical s) = ρ := by
    unfold gram canonical
    rw [Fintype.sum_unique,s.hs,s.ss]
  have e : gram (dag (canonical s)) = ρ := by
    unfold gram dag canonical
    rw [Fintype.sum_unique,s.hs,s.hs,s.ss]
  refine (below_cost ha s s (plan hr h e)).trans_eq ?_
  rw [split_cost ha s s h e]
  have hz (i) : adjust s s (canonical s) (A i) = 0 := by
    rw [adjust,identity_corr s _ (ha i)]
    ring
  simp [hz]

end
end AMC

-- Take each infimum directly, even when a corrected distance vanishes.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
open scoped Kronecker
open DePalmaTrevisan
variable {n k : ℕ} {j l : Type} [Fintype j] [Fintype l]
variable {C : j → Sq n} {D : l → Sq n} {ρ ω τ : Sq n}

variable {A : Fin k → Sq n}

theorem take_inf (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω)
    (hr : IsState ρ) (hw : IsState ω) (d z : ℝ)
    (h : ∀ π ∈ couplings ρ ω, d ≤ Real.sqrt (cost A π - (offset s A + offset t A)) + z) :
    d ≤ divergence A ρ ω + z := by
  rw [divergence,self_sq ha s hr,self_sq ha t hw,
    show (offset s A + offset s A + (offset t A + offset t A))/2 =
      offset s A + offset t A by ring]
  by_cases e : d ≤ z
  · exact le_trans e (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_iff_add_le]
  apply le_csInf ((exists_plan hw hr).image _)
  rintro _ ⟨π,hπ,rfl⟩
  have hl := cost_lower ha t s hπ
  have hn : 0 ≤ cost A π - (offset s A + offset t A) := by linarith
  have he := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge e))
    (sub_le_iff_le_add.mpr (h π hπ)) 2
  rw [Real.sq_sqrt hn] at he
  linarith

theorem pair_plans (ha : ∀ i, (A i).IsHermitian) (s : Root ρ) (t : Root ω) (u : Root τ)
    (hr : IsState ρ) (ht : IsState τ)
    {π θ : M (Fin n × Fin n)} (hπ : π ∈ couplings ρ ω) (hθ : θ ∈ couplings ω τ) :
    divergence A ρ τ ≤ Real.sqrt (cost A π - (offset s A + offset t A)) +
      Real.sqrt (cost A θ - (offset t A + offset u A)) := by
  obtain ⟨B,rfl,hb,hb'⟩ := recover_plan hπ
  obtain ⟨D,rfl,hd,hd'⟩ := recover_plan hθ
  have he : gram (dag (dag B)) = ω := by rw [dag_dag,hb]
  have hp := plan ht ((glue_gram t he hd').trans hd) ((glue_right t he hd').trans hb')
  have hi := below_cost ha u s hp
  rw [split_cost ha u s ((glue_gram t he hd').trans hd) ((glue_right t he hd').trans hb')] at hi
  have h1 : cost A (bi B) - (offset s A + offset t A) =
      ∑ i, adjust s t (dag B) (A i) := by
    rw [split_cost ha t s hb hb']
    simp only [adjust,corr_rev,add_comm (sqM (place t _))]
    ring
  have h2 : cost A (bi D) - (offset t A + offset u A) =
      ∑ i, adjust u t D (A i) := by
    rw [split_cost ha u t hd hd']
    ring
  rw [divergence,self_sq ha s hr,self_sq ha u ht,h1,h2]
  refine le_trans (Real.sqrt_le_sqrt ?_) (adjust_sum s t u hb' he hd hd' A ha)
  linarith

theorem triangle (ha : ∀ i, (A i).IsHermitian) (hr : IsState ρ) (hw : IsState ω) (ht : IsState τ) :
    divergence A ρ τ ≤ divergence A ρ ω + divergence A ω τ := by
  obtain ⟨s⟩ := has_root _ hr.1
  obtain ⟨t⟩ := has_root _ hw.1
  obtain ⟨u⟩ := has_root _ ht.1
  apply take_inf ha s t hr hw
  intro π hπ
  rw [add_comm]
  apply take_inf ha t u hw ht
  intro θ hθ
  rw [add_comm]
  exact pair_plans ha s t u hr ht hπ hθ

end
end AMC
