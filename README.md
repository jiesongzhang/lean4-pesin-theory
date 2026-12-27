# Pesin theory in Lean 4

[![Lean](https://github.com/jiesongzhang/lean4-pesin-theory/actions/workflows/lean.yml/badge.svg)](https://github.com/jiesongzhang/lean4-pesin-theory/actions/workflows/lean.yml)

This library develops the local geometry of Pesin theory. The first result
constructs a **C¹ fast graph in a sequence of charts**, identifies exactly
which points track the reference trajectory and proves tangency at the center.
The only direct dependency is mathlib. The project uses Lean 4.36.0.

## Local theorem

Let $S,V$ be separable real Banach spaces with their Borel structures and
equip $S\times V$ with the maximum norm. Consider measurable maps $F_n$
with $F_n(z_n)=z_{n+1}$. For $g>0$, let $K_n$ be the closed ball of
radius $e^{-gn}$ about $z_n$. For a trajectory $x_{n+1}=F_n(x_n)$ write

$$
\mathcal T_g=\{x_0 : x_n\in K_n\text{ for all }n\ge 0\}.
$$

[DerivativeBounds.fast_graph](Pesin/DerivativeCriterion.lean) assumes that
each $F_n$ is C¹ near every point of $K_n$ and

$$
DF_n(z_n)=A_n\oplus D_n,\qquad
\sup_{x\in K_n}\lVert DF_n(x)-DF_n(z_n)\rVert\le\varepsilon.
$$

Here $D_n$ is invertible, $\varepsilon\ge0$ and the uniform estimates are

$$
\lVert A_n\rVert+\varepsilon\le e^{-r},\qquad
g<r,\qquad \lVert D_n^{-1}\rVert\le R,\qquad
R(\varepsilon+e^{-g})<1.
$$

Then there is a measurable $h:S\to V$ with

$$
\mathcal T_g=\{z_0+(s,h(s)):\lVert s\rVert\le1\},\qquad
h(0)=0,\qquad Dh(0)=0.
$$

The map $h$ is C¹ on the **open** unit ball. Its Lipschitz constant on the
closed ball is bounded by a number strictly less than one. The
[parametrization](Pesin/Parametrization.lean) preserves distances in the
product norm and its derivative at zero is the inclusion $u\mapsto(u,0)$.
The trajectories with parameters $s,t$ satisfy

$$
\lVert x_n(s)-x_n(t)\rVert\le e^{-gn}\lVert s-t\rVert.
$$

The statements also allow general real weights. Positive weights yield
exponential contraction. Applying the criterion to maps in reverse time
selects expanding directions of the original dynamics.

[WeightedChart.fast_graph](Pesin/FastGraph.lean) uses two direct
estimates on differences in place of the block derivative bounds.
For this version, tangency follows if each derivative at the reference
point preserves the horizontal space. The estimate and the regularity
conclusion concern the whole chart graph, without exceptional sets.

## Proof

1. [Rescale displacements](Pesin/WeightedUpdate.lean) by $e^{gn}$.
   Prescribe the initial horizontal coordinate and solve for the next
   horizontal coordinate and the current vertical coordinate together.
   [Picard iteration](Pesin/SequencePicard.lean) gives a measurable
   solution. [Uniqueness](Pesin/Tube.lean) characterizes its image in
   the original coordinates.
2. [Linearize the equations](Pesin/LinearOrbit.lean) on a Banach space
   of bounded sequences of operators. The linear solution has norm
   at most one at every time.
3. For a desired accuracy, [choose a finite horizon](Pesin/CrossError.lean).
   With contraction constant $q<1$, the contribution from the unknown
   tail is at most $2q^N$ times the initial separation. The finitely many
   remaining two-point Taylor errors give a
   [strict derivative](Pesin/StrictOrbit.lean). This needs no common
   modulus of continuity for the derivatives of all the maps.
4. [Strict differentiability](Pesin/StrictCalculus.lean) throughout the
   open ball gives C¹ regularity. At the reference point the vertical
   linearized equation is homogeneous and contractive, so the bounded
   solution has [zero vertical component](Pesin/Tangent.lean).

## A curved example

[Parabola.lean](Pesin/Parabola.lean) verifies the hypotheses explicitly for
$F(x,y)=(x/4,y/2+x^2/16)$ and $g=\log 3$. The points satisfying
$\lVert F^n(x,y)\rVert\le 3^{-n}$ for all $n\ge0$ form exactly the arc
$y=-x^2/7$ over $[-1,1]$. The [example test](test/Example.lean) applies
the main theorem to the same map.

## Build and check

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Example.lean
lake env lean -DwarningAsError=true test/Axioms.lean
```

```lean
import Pesin

#check Pesin.DerivativeBounds.fast_graph
#check Pesin.WeightedChart.fast_graph
#check Pesin.FastGraph.image_disk
#check Pesin.FastGraph.disk_tangent
#check Pesin.parabolic_graph
```

The audit covers every source module, including private declarations.
It allows only `propext`, `Classical.choice` and `Quot.sound`.

## Optional Ledrappier–Young integration

[Atlas.graph_contDiff](integration/LedrappierYoung.lean) applies the theorem
to the same jointly measurable family of graphs constructed by
`MovingChart.Atlas.graph` in the Ledrappier–Young repository. Each graph
still lifts to actual points tracking the backward orbit. The new result
gives C¹ regularity in the horizontal parameter under the local chart
smoothness assumption and tangency when the derivatives at the centers
preserve the horizontal spaces.

To check the integration, build both repositories first. Use the
[LY revision tested here](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/72619252da451a6f45ab6812d570405f1316c4f1)
and run the following command from this repository.

```sh
bash integration/check.sh /path/to/lean4-ledrappier-young
```

The optional test stays outside the default Lake target and its CI audit.
The library itself depends only on mathlib.

## Scope and provenance

The theorem takes a sequence of charts satisfying explicit estimates as
input. Further work includes deriving such charts along Oseledets regular
orbits on a manifold, transferring the tangent spaces through the coordinate
changes, comparing with the measurable partitions used in the
[Ledrappier–Young project](https://github.com/jiesongzhang/lean4-ledrappier-young),
and proving absolute continuity of the relevant holonomies.

The measurable orbit construction, some chord estimates and the parabola
example adapt code from
[lean4-ledrappier-young at 7261925](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/72619252da451a6f45ab6812d570405f1316c4f1/LedrappierYoung).
See [NOTICE](NOTICE) for the file correspondence. This project includes
AI-assisted proofs and documentation. Released under [Apache-2.0](LICENSE).
