import Mathlib

open scoped BigOperators Matrix ComplexOrder

abbrev MistaFiurasek.Word (α : Type*) (n : ℕ) := Fin n → α

def MistaFiurasek.occupation {α : Type*} {n : ℕ}
    (w : MistaFiurasek.Word α n) : Multiset α := List.ofFn w

def MistaFiurasek.sectorWords {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (a : Multiset α) : Finset (MistaFiurasek.Word α n) :=
  Finset.univ.filter (fun w => MistaFiurasek.occupation w = a)

def MistaFiurasek.multiplicity {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (a : Multiset α) : ℕ := (MistaFiurasek.sectorWords n a).card

noncomputable def MistaFiurasek.sectorVector {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (a : Multiset α) : MistaFiurasek.Word α n → ℂ :=
  fun w => if w ∈ MistaFiurasek.sectorWords n a then
    ((Real.sqrt (MistaFiurasek.multiplicity n a : ℝ) : ℂ)⁻¹) else 0

noncomputable local instance MistaFiurasek.decEq (α : Type*) : DecidableEq α :=
  Classical.typeDecidableEq α

noncomputable local instance MistaFiurasek.occFintype (N d : ℕ) :
    Fintype ({n : Fin d → ℕ // ∑ i, n i = N}) :=
  Fintype.ofEquiv (Sym (Fin d) N) (Sym.equivNatSumOfFintype (Fin d) N)

open MistaFiurasek

/-- The projector onto the symmetric word subspace of N+1 qudits, Eq. (14). -/
noncomputable def MistaFiurasek.symmetricProjector (N d : ℕ) :
    Matrix (Fin (N + 1) → Fin d) (Fin (N + 1) → Fin d) ℂ :=
  ∑ t : ({n : Fin d → ℕ // ∑ i, n i = (N+1)}),
    Matrix.vecMulVec ((sectorVector _ ((Sym.equivNatSumOfFintype _ _).symm t).val))
      (star ((sectorVector _ ((Sym.equivNatSumOfFintype _ _).symm t).val)))

/-- Embed an input occupation vector tensored with one output basis vector. -/
noncomputable def MistaFiurasek.occupationEmbedding (N d : ℕ) :
    Matrix (Fin (N + 1) → Fin d) ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d) ℂ :=
  fun w x => (sectorVector _ ((Sym.equivNatSumOfFintype _ _).symm x.1).val) (fun i : Fin N => w i.castSucc) *
    if w (Fin.last N) = x.2 then 1 else 0

/-- Eq. (12): normalize the partially transposed projector and compress. -/
noncomputable def MistaFiurasek.RF (N d : ℕ) :
    Matrix ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d)
      ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d) ℂ :=
  (((((N+1) + d - 1).choose (d - 1)) : ℂ)⁻¹) •
    ((occupationEmbedding N d)ᴴ *
      (Matrix.of (fun (u v : Fin (N+1) → Fin d) => symmetricProjector N d
        (Fin.snoc (fun i : Fin N => v i.castSucc) (u (Fin.last N)))
        (Fin.snoc (fun i : Fin N => u i.castSucc) (v (Fin.last N))))) * occupationEmbedding N d)

noncomputable def MistaFiurasek.outputReferenceProjector (N d : ℕ) :
    Matrix ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d)
      ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d) ℂ :=
  Matrix.kronecker (1 : Matrix ({n : Fin d → ℕ // ∑ i, n i = N})
    ({n : Fin d → ℕ // ∑ i, n i = N}) ℂ)
    (Matrix.diagonal (fun i : Fin d => if i.val = 0 then (1 : ℂ) else 0))

noncomputable def MistaFiurasek.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

/-- Eq. (10): project the output onto the reference state, trace it out, and tensor the identity. -/
noncomputable def MistaFiurasek.RG (N d : ℕ) :
    Matrix ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d)
      ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d) ℂ :=
  Matrix.kronecker (partialTraceRight (RF N d * outputReferenceProjector N d))
    (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The optimal curve of Eq. (2), giving both an upper bound and attainment. -/
def wishpool_target_prop : Prop :=
  ∀ N d : ℕ, 1 ≤ N → 2 ≤ d → ∀ G₀ : ℝ,
    (N : ℝ) / ((N : ℝ) + d - 1) ≤ G₀ → G₀ ≤ ((N : ℝ) + 1) / ((N : ℝ) + d) →
    IsGreatest {F : ℝ | ∃ χ : Matrix ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d)
      ({n : Fin d → ℕ // ∑ i, n i = N} × Fin d) ℂ,
      χ.PosSemidef ∧ χ.trace = (((N + d - 1).choose (d - 1)) : ℂ) ∧
        (χ * RG N d).trace.re = G₀ ∧ F = (χ * RF N d).trace.re}
      (1 / ((N : ℝ) + d) +
        (Real.sqrt (((d : ℝ) - 1) * (((N : ℝ) + 1) / ((N : ℝ) + d) - G₀)) +
          Real.sqrt ((N : ℝ) * (G₀ - (N : ℝ) / ((N : ℝ) + d)))) ^ 2)
