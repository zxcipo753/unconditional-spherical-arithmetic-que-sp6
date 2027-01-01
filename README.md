# Unconditional arithmetic quantum unique ergodicity for spherical cusp forms on Sp₆ at full level

Qian Peng and Peiwei Wu · First released January 1, 2027 · v1.0.1  
[First release v1.0.0 DOI · 10.5281/zenodo.25868322](https://doi.org/10.5281/zenodo.25868322) ·
[Concept DOI · 10.5281/zenodo.25868321](https://doi.org/10.5281/zenodo.25868321)

## The theorem

The [manuscript](main.tex) concerns the full-level quotient
$Y=\mathrm{Sp}_6(\mathbb Z)\backslash\mathrm{Sp}_6(\mathbb R)/\mathrm U(3)$.
Theorem 1 concerns any sequence of smooth, norm-one spherical cusp forms, joint
eigenfunctions of the invariant differential operators and the ordinary
spherical Hecke algebra of $\mathrm{Sp}_6$ at every finite prime. As their
positive Laplace eigenvalues tend to infinity, it gives convergence
of the mass measures to invariant probability against every bounded
continuous test on $Y$.

The ordered lift averages over the compact centralizer of the **limiting**
diagonal. Every such frame limit is Haar probability, with surviving mass
$\lambda$ and Haar mass $c$ satisfying $c=\lambda=1$. Repeated and zero
spectral coordinates are allowed. There is no Ramanujan or genericity
hypothesis and no exclusion of CAP forms or other cuspidal packets.
The fixed congruence cover is auxiliary. The theorem concerns degree
three at full level.

## Reading the proof

Sections 2–5 compare cusp heights at the three maximal parabolics.
Maximizing over a full-level joint eigenspace gives tightness.
On a fixed band the estimates rule out a nonzero finite-norm section
satisfying the transported equations on every isotropic sheet. Section 6
constructs such a section if a fixed nonzero real isotropic subspace
becomes rational after frame transport on a set of positive limiting mass.

Sections 7–9 obtain leaf symmetry when at least two pairs move. With one
moving pair the four-dimensional symplectic kernel is too large for the
same count. Section 13 shows that if symmetry fails, two-sided returns
force the image of a fixed symplectic plane under the frame to be
rational. The plane exclusion in
Sections 11–12 applies independently of the algebraic reduction in
Section 10. It supplies the missing symmetry before that reduction is
used for one pair. Section 14 concludes the proof.

## Moment bounds and examples

The proof expands powers in the ambient Hecke algebra before restricting the endpoints
to lattices where the projector is integral. For every sufficiently large
prime and every unitary auxiliary pair for which this restriction is
positive on squares, Lemma 12.1 gives a spectral choice of a **single**
$L\in\{Z,Y_2,Y_3\}$ with
$V(L)\ge c_0>0$ and $K(L)\le C V(L)^2$.
Here $V$ is the variance and $K$ the fourth centered moment. The constants
are absolute. The operator can depend on the prime and the pair.
Section 12.1 applies the bound without a rate for the denominator tail.

Section 12.2 gives the general formula for $V(Z)$ and tests repeated
coordinates using normalized Siegel induction. The closed formulas for
both moments of $Z$ use the trivial $\mathrm{Sp}_4$ factor. For $Y_2$
they also impose $s=t+1+p^{-1}=0$, where $V(Z)=0$. At $t=-1$ one
instead has $s=p^{-1}$. Appendix A proves the specialized formulas.

## Reproducing the finite calculations

The command for [verify.py](verify.py) uses Python 3.9 or later from this directory.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

The script uses the standard library and reads the adjacent `main.tex`.
A failed check raises an exception. The first test compares TeX tokens
for the two lifts, marked transport, incidence reversals and rational
sheets. It detects changes to the printed expressions. The remaining
tests use integers and rational arithmetic.

### Identities and independent calculations

- The slope sign follows by substitution. The residual comparison uses
  the maximizing index against zero. Neither tests orthogonality.
  The grouped calculation separately accumulates reverse loads for
  (degree, number of places) equal to (4,5), (6,4), (8,3), (12,3) and
  (16,3). In the last box each level runs from 0 through 16. After the
  initial 1 the weights are all 3, alternating 2 and 3, or all 1.
- The centralizer test compares sorted weights through rank 20.
  Direct maximization over signed permutations covers ranks 2–5 and
  total weights 1–5. The transvection test substitutes the proposed
  bound into the saving inequality.
- The incidence calculation counts neighbor lifts at a fixed $R$ and
  compares containment with projective incidence at 3 and 7. At a
  fixed $S$ it tests the reverse list by enumerating all intermediate
  planes. Separate atomic examples use unequal masses, a change of
  level and a common basis after reversal. The scalar shift test keeps
  the first 20 outputs of length 40. The noncommuting $3\times3$ test
  uses every input column at lengths 5, 9, 17 and 40, discarding only
  the top three output levels affected by truncation.
- Appendix A uses 205 rational nodes for $Z$ and 41 for $Y_2$ at $s=0$.
  A different multiplication rule gives 805 nodes for $Z$. Both routes
  share the plane recurrence, split convention and centering. Exactness
  uses the degree bounds in the appendix. The direct rule comparison
  covers the first column at 3 and 7 in 34 cases. The 18 raw powers
  are counted separately.
- All Laurent coefficients are compared for 19 two-column shapes after
  clearing the Weyl denominator. Further checks cover the six comparisons
  on comparable supports, the combined squares, four boundary chains,
  two ties, 1,024 scale inputs, 500 variance tuples and eight formal
  repeated-coordinate evaluations.

### Sample restrictions

The compressed raw moments use 144 iterations on 132 distinct triples
$(p,j,t)$, with repeats at 3, 5 and 11. With $s_2=p^2(1+|t|)$ and
$s_3=p^2$, the 88 growth tests compare the raw fourth moment with
$10^6s_j^2$ for $Y_2$ throughout and for $Y_3$ only when $|t|\le5$.
For $p\ge101$ the maximum of $V(Y_j)/s_j$ over those same eligible
columns must exceed $1/10$ in 24 samples. The extra endpoint
comparison uses $p=10007$, $t=-1$.

The count at 2 concerns axes only. Direct neutral matrix enumeration
uses 3 and 5. The primitive ternary tests omit the zero form and run
only at 3 and 5. Phase histograms include the ring modulo 9, where
the field slope and incidence tests are skipped. Those tests use 3, 5
and 7. These examples do not establish analytic operator bounds,
uniform moment selection, disintegration or Theorem 1.

## File integrity

The six hashes in [SHA256SUMS.txt](SHA256SUMS.txt) cover the public
deposit payload. The manifest excludes itself and the repository
upload descriptor `.zenodo.json`. To check the payload, run
`shasum -a 256 -c SHA256SUMS.txt` in this directory.

## Citation and license

[CITATION.cff](CITATION.cff) lists the authors and identifiers.
Correspondence goes to Qian Peng at
[qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

Copyright © 2027 Qian Peng and Peiwei Wu.

The manuscript (main.pdf and main.tex) is licensed under CC BY 4.0. The verification code (verify.py), documentation and metadata are licensed under MIT.

[LICENSE](LICENSE) gives the terms for these files.

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
