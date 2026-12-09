import Mathlib

open scoped BigOperators ComplexOrder Kronecker

def DePalmaTrevisan.IsState {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def DePalmaTrevisan.couplings {n : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
  {π | IsState π ∧
    (fun i j => ∑ b, π (i, b) (j, b)) = σ ∧
    (fun i j => ∑ a, π (a, i) (a, j)) = ρ.transpose}

noncomputable def DePalmaTrevisan.cost {n k : ℕ}
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (π : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : ℝ :=
  ∑ j, let B := A j ⊗ₖ 1 - 1 ⊗ₖ (A j).transpose
       RCLike.re (B * π * B).trace

noncomputable def DePalmaTrevisan.squaredDistance {n k : ℕ}
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf (cost A '' couplings ρ σ)

noncomputable def DePalmaTrevisan.divergence {n k : ℕ}
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (squaredDistance A ρ σ - (squaredDistance A ρ ρ + squaredDistance A σ σ) / 2)

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ),
    (∀ j, (A j).IsHermitian) →
    ∀ (ρ ω τ : Matrix (Fin n) (Fin n) ℂ),
      DePalmaTrevisan.IsState ρ → DePalmaTrevisan.IsState ω → DePalmaTrevisan.IsState τ →
      DePalmaTrevisan.divergence A ρ τ ≤
        DePalmaTrevisan.divergence A ρ ω + DePalmaTrevisan.divergence A ω τ
