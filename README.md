# Unconditional arithmetic quantum unique ergodicity for spherical cusp forms on Sp₆ at full level

Qian Peng and Peiwei Wu  
First release, January 1, 2027 · v1.0.0

## The preprint

The manuscript presents a proposed proof of arithmetic quantum unique ergodicity on
$\mathrm{Sp}_6(\mathbb Z)\backslash\mathrm{Sp}_6(\mathbb R)/\mathrm U(3)$.
The forms are smooth, spherical, cuspidal and normalized in $L^2$. They are joint
eigenfunctions of the invariant differential operators and of the ordinary
spherical symplectic Hecke algebra at every finite prime. As the positive
Laplace eigenvalue tends to infinity, the asserted limit of their mass measures
is invariant probability. For each ordered frame limit the surviving mass
$\lambda$ and the mass $c$ of its Haar component satisfy $c=\lambda=1$.

The assertion includes spectral walls, with repeated or zero coordinates.
It imposes no Satake bound and excludes no CAP forms or other cuspidal packets.
The proof uses a fixed principal congruence cover for full-level pullbacks.
Its conclusion concerns degree three at full level. It makes no claim for
general higher-level forms, varying levels or higher symplectic degrees.

## Reading the argument

The complete source and bibliography are in [main.tex](main.tex).
Sections 2–5 treat the three maximal parabolics and the possibility of escape
of mass. The estimates use a scale chosen separately for each eigenspace.
Sections 6–10 study a fixed limiting measure and specify which conditional
probabilities retain the Hecke equations. Sections 11–12 exclude a rational
symplectic plane by compressing the Hecke operators to split lattices.
A Bernstein deformation bounds one auxiliary Satake coordinate. The proof
then selects one of three columns using its second and fourth centered
moments. Section 13 treats the direction with only one moving pair.
Section 14 concludes the argument and lists the classical results used.

## Reproducing the finite calculations

From the directory containing [verify.py](verify.py), run

```sh
python3 -I -B verify.py
```

The program uses Python 3.8 or later and only the standard library. It needs
no data files or network access and can be run from any working directory
by giving the path to the script. A failed check raises an exception.

Section 12.1 gives the degree bounds for exact rational interpolation of
the centered moments with the trivial Sp₄ factor. The program uses Weyl
products at 246 nodes and independently checks the first-column formula
at 805 nodes using the multiplication rule. It also compares the folded
two-column characters with Weyl determinants and checks the six split
comparisons, four chains and two scale ties in Section 12.

The other calculations test finite instances of the local counts,
polynomial relations, incidence estimates and shift identities. Exit
status zero means those calculations passed. The deformation argument,
operator inequalities, limiting measures and dynamical arguments still
require independent mathematical review.

## Citation and license

[CITATION.cff](CITATION.cff) contains the release metadata.
Correspondence may be addressed to Qian Peng at
[qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

Copyright © 2027 Qian Peng and Peiwei Wu. The manuscript source and
verification program are distributed under the [MIT License](LICENSE).
Retain the copyright and permission notices in copies or substantial
portions. The material is provided without warranty.
