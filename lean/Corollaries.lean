module

public import Li2Project.Dilog.Multiplicative
public import Li2Project.Dilog.MixedFamily

/-!
# Statement catalogue: corollaries of the `Li2Transcendental` theorems

**Status: NOT COMPILED in this repository.**  These are thin wrappers around
theorems proved and kernel-checked in `siqiliu-tsinghua/Li2Transcendental`
(commit `9b1b8681fc28c2817712f312f75ec0d5346491e8`).  To check them, copy
this file into that repository (for example next to `Li2Project/Core.lean`)
and run

    lake env lean Li2Corollaries.lean

with the upstream toolchain (`lean-toolchain`: leanprover/lean4:v4.34.1).

The mathematical statements are those of `paper/note.md`:

* `master_dilog`      — engine of Theorem A (signed primes, dilogarithms);
* `master_logOrDilog` — engine of Theorem B (log / lower / upper per index);
* `master_zeta`       — engine of Theorem C (adjoin the `zetaAndL` family).

The passage from an abstract multiplicatively independent family `z : ι → ℂ`
to the signed primes `z p = ±p` is the elementary unique-factorisation
lemma proved in `paper/note.md` §2 (step 2); it is not formalised here.
-/

@[expose] public noncomputable section

namespace Li2Corollaries

open Li2Project
open OAI.NumberTheory.Transcendence IntermediateField

/-- Theorem A engine: for any multiplicatively independent family of
nonzero algebraic numbers `z`, any choice of branch `b` gives algebraic
independence of `π, G` and the chosen dilogarithm branches. -/
theorem master_dilog {ι : Type*} {z : ι → ℂ}
    (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (b : ι → Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (piPair catalan) (fun i => if b i then upper (z i) else li2 (z i))) :=
  independent_dilogs hz hm b

/-- Theorem B engine: each index may instead supply a principal logarithm. -/
theorem master_logOrDilog {ι : Type*} {z : ι → ℂ}
    (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (kind : ι → Option Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (piPair catalan) (fun i => logOrDilog (kind i) (z i))) :=
  independent_logOrDilog hz hm kind

/-- Theorem C engine: adjoin `zetaAndL` (odd zeta values, MZV generators,
nontrivial primitive Dirichlet L-values, in particular Catalan's constant). -/
theorem master_zeta {ι : Type*} {z : ι → ℂ}
    (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (kind : ι → Option Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (fun _ : Unit => piC)
        (Sum.elim zetaAndL fun i => logOrDilog (kind i) (z i))) :=
  zetaAndL_with_logOrDilog hz hm kind

end Li2Corollaries
