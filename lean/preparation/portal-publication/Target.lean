import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- The tensor amplification of a matrix map acts on the input indices. -/
noncomputable def CDPRPptIpt.amplify {𝕜 : Type} [RCLike 𝕜] {n m r : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜)
    (P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜) :
    Matrix (Fin m × Fin r) (Fin m × Fin r) 𝕜 :=
  fun a b => Φ (fun i j => P (i, a.2) (j, b.2)) a.1 b.1

def CDPRPptIpt.IsCompletelyPositive {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  ∀ (r : ℕ) {P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜},
    P.PosSemidef → (CDPRPptIpt.amplify Φ P).PosSemidef

/-- The cone of finite sums of rank-one positive product matrices. -/
def CDPRPptIpt.SEP (𝕜 : Type) [RCLike 𝕜] (m r : ℕ) :
    Set (Matrix (Fin m × Fin r) (Fin m × Fin r) 𝕜) :=
  {X | ∃ (k : ℕ) (x : Fin k → Fin m → 𝕜) (y : Fin k → Fin r → 𝕜),
    X = ∑ j, Matrix.kroneckerMap (· * ·)
      (Matrix.vecMulVec (x j) (star (x j)))
      (Matrix.vecMulVec (y j) (star (y j)))}

def CDPRPptIpt.IsEB {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  ∀ (r : ℕ) (P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜),
    P.PosSemidef → CDPRPptIpt.amplify Φ P ∈ CDPRPptIpt.SEP 𝕜 m r

/-- The Choi matrix with the input factor first. -/
noncomputable def CDPRPptIpt.choi {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 :=
  fun a b => Φ (Matrix.single a.1 b.1 1) a.2 b.2

/-- Ordinary transpose on the input tensor factor. -/
def CDPRPptIpt.ptFirst {𝕜 : Type} {n m : ℕ}
    (C : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 :=
  fun a b => C (b.1, a.2) (a.1, b.2)

def CDPRPptIpt.IsPPT {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  CDPRPptIpt.IsCompletelyPositive Φ ∧ (CDPRPptIpt.ptFirst (CDPRPptIpt.choi Φ)).PosSemidef

def CDPRPptIpt.IsIPT {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  CDPRPptIpt.IsCompletelyPositive Φ ∧ CDPRPptIpt.ptFirst (CDPRPptIpt.choi Φ) = CDPRPptIpt.choi Φ

def CDPRPptIpt.PPT2C : Prop :=
  ∀ (n : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
    CDPRPptIpt.IsPPT Φ → CDPRPptIpt.IsEB (Φ ∘ₗ Φ)

def CDPRPptIpt.IPT2 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (n : ℕ) (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜),
    CDPRPptIpt.IsIPT Φ → CDPRPptIpt.IsEB (Φ ∘ₗ Φ)

/-- The equivalence question after Proposition 9.9 of arXiv:2207.02510v2, page 25. -/
def wishpool_target_prop : Prop :=
  (CDPRPptIpt.PPT2C ↔ CDPRPptIpt.IPT2 ℂ) ∧ (CDPRPptIpt.IPT2 ℂ ↔ CDPRPptIpt.IPT2 ℝ)
