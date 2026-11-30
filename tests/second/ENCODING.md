> **About this file.** This is the working specification of the conditions from which the second
> program (`enc2.py`) was written, by a run of the AI system that was given this text and nothing
> else: at that time the file ended with Section 4. Sections 5 to 7 were added later and report
> what was found afterwards, among other things that the conditions can be reduced to what the
> paper calls (T) and (K) (Section 5; `run.py` applies that reduction to `enc2.py`). The file names
> in it are those of the authors' working directory: `chord_sat.py` and `tri_sat.py` are the
> program of `thrackle/conditions.py` before it was reduced to (T) and (K), and "Condition A, B, C"
> are "the orders are linear", (K), and the triangle conditions in their fuller form.

# The conditions, stated exactly, and why every plane thrackle satisfies them

Written 2026-11-26 from a line-by-line reading of `chord_sat.py` (function `build`) and
`tri_sat.py` (function `tri_constraints`). This is the specification of the formulas behind
`BOUND.md` and the statement that must be true for their "no solution" answers to mean anything.
Only one direction is claimed and used:

> **Theorem N (necessity).** If a graph G has a thrackle drawing on the sphere with a given
> rotation at each vertex, then the conditions of Sections 2 to 4 have a solution.

The converse is false in rare cases (Section 6) and is never used.

Sections 1 to 4 are meant to be enough to write a second encoder without seeing the first.

## 1. Drawings and their data

**Graph.** G is a finite simple graph. Every edge is given an arbitrary direction, from its *tail*
to its *head*. Two different edges are *adjacent* if they share an end vertex and *independent*
otherwise.

**Drawing.** Vertices are distinct points of the sphere, edges are simple arcs between their ends
that pass through no other vertex. In a thrackle drawing two adjacent edges have only their common
end in common, and two independent edges have exactly one common point, at which they cross
transversally. No three edges pass through one point other than a common end (this can always be
arranged by a small move). The sphere is oriented, so "left", "right", "clockwise" and
"counterclockwise" make sense.

**Data.**

- *Sign.* For independent edges e, f let sgn(e, f) = +1 if e passes from the left of f to the right
  of f at their crossing (left and right with respect to the direction of f), and −1 otherwise.
  Then sgn(f, e) = −sgn(e, f).
- *Order.* For an edge e, its crossings with the edges independent of e are distinct points; they
  are linearly ordered from the tail of e to its head. Write f <_e g if e meets f before g.
- *Rotation.* For a vertex u of degree at least 3, the counterclockwise cyclic order rot(u) of the
  edges at u.

**Unknowns of the formula.** One Boolean S(e, f) per unordered independent pair (meaning
sgn(e, f) = +1 for the pair written with e before f in the fixed numbering of edges); one Boolean
per edge e and unordered pair {f, g} of edges independent of e (meaning f <_e g). The rotations are
given, not unknown: the formula is built for one rotation system, and one representative of each
class under mirror image and graph automorphisms is enough, because a mirror image of a thrackle is
a thrackle with all signs and rotations reversed.

## 2. Condition A: orders are linear

For every edge e and every three edges f, g, h independent of e: not (f <_e g and g <_e h and
h <_e f), and not the reverse cycle.

*Necessity.* Positions along an arc are linearly ordered. []

## 3. Condition B: cutting along an edge (chord identities)

Fix an edge r with tail x and head y. Everything in this section is relative to r, and the
condition is imposed for every choice of r.

**Legs.** Let e ≠ r.

- If e is adjacent to r, e has one leg: all of e. It is attached to the end z of e that is not on
  r and it *ends at the corner* x or y where e meets r.
- If e is independent of r, e has two legs: the part from its tail to its crossing with r, attached
  to the tail, and the part from that crossing to its head, attached to the head. If
  sgn(e, r) = +1 the tail leg *ends on the left side* of r and the head leg on the right side; if
  sgn(e, r) = −1 the other way round.

So every vertex z not on r carries one leg for each edge at z.

**Order of leg ends.** Leg ends are arranged on a circle in this cyclic order, called
counterclockwise:

1. the ends on the left side of r, in the order of their crossings along r from x to y;
2. the legs ending at the corner y, in clockwise rotation order at y starting just after r;
3. the ends on the right side of r, in the order of their crossings along r from y to x;
4. the legs ending at the corner x, in clockwise rotation order at x starting just after r.

("Clockwise starting just after r" is the reverse of the counterclockwise list of the other edges
at that vertex starting just after r. At a vertex of degree 2 there is one such leg.) For three
leg ends P, Q, X write X ∈ (P, Q) if X lies strictly on the way from P to Q in this cyclic order.

**B1 (star).** For a vertex z not on r of degree at least 3 and three edges a, b, c at z that occur
in this order in the counterclockwise rotation at z (as a subsequence of the list rot(z), which is
read as a cyclic order): the end of the leg of b lies in (end of the leg of a, end of the leg of c).

**B2 (chord identity).** A *chord* is a pair of different edges (e1, e2) at one vertex z not on r,
oriented from the end of the leg of e1, through z, to the end of the leg of e2. One identity is
imposed for every unordered pair of chords at two different vertices z ≠ w (reversing a chord or
exchanging the two chords changes the sign of both sides, so the choice of orientation does not
matter). This includes z and w adjacent with the edge zw in both chords; that edge then
contributes no term with itself, and its two legs end on opposite sides of r. For chords
(e1, e2) at z and (f1, f2) at w, with leg ends P1, P2 and P3, P4:

    sum over e in {e1, e2}, f in {f1, f2}, e and f independent, crossing of e and f lying on the
    leg of e at z and on the leg of f at w,   of   sgn(e, f) · o(e) · o(f)
        =  [P3 ∈ (P1, P2)] − [P4 ∈ (P1, P2)]

Here o(e1) = +1 if the direction of e1 points towards z and −1 otherwise, o(e2) = +1 if the
direction of e2 points away from z and −1 otherwise; the same for f1, f2 at w. The crossing of e
with f lies on the leg of e at z: always, if e is adjacent to r; if e is independent of r, when z
is the tail of e and f <_e r, or z is the head of e and r <_e f.

*Necessity.* Take a thin closed neighbourhood N of r, a disc that meets every edge crossing r in a
short piece around the crossing and every edge adjacent to r in a short initial piece. The rest of
the sphere is a closed disc D. Its boundary, traversed with D on the left, runs along the left
side of r from x to y, around y, along the right side from y to x, and around x; around each end
of r it passes the other edges at that vertex in clockwise order as seen from that vertex,
starting after r. Inside D every leg is an arc from its vertex to the boundary, ending at the
point just described. So the cyclic order above is the order of the leg ends on ∂D.

*B1.* Three legs at z are arcs from z to ∂D with only z in common. The legs of a and c form an
arc A from the end of a through z to the end of c. At z, the edges that leave between a and c in
the counterclockwise rotation lie on the right of A, and they do not cross A, so the leg of b ends
on the part of ∂D to the right of A. The part of ∂D on the left of A runs from the end of c to
the end of a, so the part on the right is the open arc from the end of a to the end of c.

*B2.* The two chords are arcs A (from P1 to P2) and B (from P3 to P4) in D with ends on ∂D. They
have no end in common and meet only where one of e1, e2 crosses one of f1, f2 on the respective
legs; at such a point the local sign of (A, B) is sgn(e, f) · o(e) · o(f), because o records
whether the chord runs along the edge or against it. The arc A cuts D into a left part and a
right part, and B changes sides exactly at its crossings with A. At a crossing of sign +1 (A
passes from the left of B to its right) B passes from the right of A to its left. Hence the sum
of the signs is [P4 on the left of A] − [P3 on the left of A]. The boundary points on the right
of A are exactly those in (P1, P2), which gives the right-hand side. []

## 4. Condition C: triangles separate

A *triangle* consists of three edges, a piece of each (its *side*), and three *corners*:

- **type i** (vertex corner): two edges e1, e2 with a common end u and an edge r independent of
  both. Sides: e1 between u and its crossing with r; e2 likewise; r between its two crossings.
  Corners: u and the two crossings. Beyond the corner of e1 and r lie the far end of e1 and one
  end of r: the tail of r if e1 <_r e2, its head otherwise; the other end of r lies beyond the
  corner of e2 and r, with the far end of e2.
- **type v** (ear): a path g, r, h with g and h independent; here x denotes the end of r where g
  is attached and y its other end, whatever the direction of r. Sides: g between x and its
  crossing with h; all of r; h between that crossing and y. Corners: x, y and the crossing. Each
  such path gives one triangle.
- **type e** (three crossings): three pairwise independent edges; the side of each is the piece
  between its crossings with the other two. (Not used in the certified runs.)

For a triangle T the following Booleans ("colours") are introduced; they belong to T alone, and
every triangle has its own:

- one for every vertex that is not a corner of T;
- one for every crossing point of two edges neither of which is an edge of T;
- (a condition, not a new Boolean) at each corner that is a crossing of two edges of T, the ends
  of those two edges that lie beyond the corner (away from the sides) have the same colour;
- at a corner vertex z of degree at least 3, with the two edges of T at z listed as (a, b) [for
  type i: (e1, e2); for type v: (g, r) at x and (r, h) at y], one Boolean σ: an edge at z other
  than a, b *starts with colour* σ if it lies in the counterclockwise sweep from a to b at z, and
  with colour not-σ otherwise. An edge at a vertex that is not a corner starts with the colour of
  that vertex.

**C.** For every edge e that is not an edge of T, going along e from one end to the other: the
colour of the end where one starts is as above; the colour changes exactly at the crossings of e
with an edge of T that lie on the side of that edge; each crossing point of e with another edge
not in T has the colour reached there; and the colour reached at the far end is the colour with
which e starts from that end (the colour of that vertex, or the sector colour if it is a corner).

Whether a crossing lies on a side is read from the orders: on a side between two crossings c1, c2
of an edge s, the crossing with f lies on the side when exactly one of c1, c2 precedes it along s;
on a side between a vertex and a crossing, when it lies on that part of s.

*Necessity.* (1) The three sides have only the corners in common, because two edges of a thrackle
meet once, so their union is a simple closed curve Γ. By the Jordan curve theorem its complement
has two components; let the colour of a point off Γ be its component.

(2) An edge e not in T meets Γ only where it meets an edge of T, and no such point is a corner
that is a crossing (no three edges through a point). Between two consecutive meeting points e
stays in one component. Where e crosses a side at an interior point of the side it changes
component, because the crossing is transversal and Γ is locally an arc there, with one component
on each side. Where e crosses an edge of T outside its side it does not meet Γ.

(3) At a corner that is a crossing of two edges of T, Γ occupies two of the four rays and the two
other rays (the continuations of the two edges) lie in the same one of the local regions cut out
by Γ. Beyond the corner each continuation does not meet Γ again, since it could only meet the
third edge, and it meets that edge at another corner, on the other side of the piece. So the far
ends of both continuations are in the same component.

(4) At a corner vertex z, Γ occupies the rays of a and b, and the other edges at z start in one of
the two sectors between them; edges in the same sector start in the same component and edges in
different sectors in different components, again because Γ is locally an arc with one component on
each side. An edge that starts at z does not meet Γ at z again.

(5) A vertex that is not a corner is not on Γ, since an edge passes through no vertex other than
its ends and the ends of the three edges that are not corners are beyond the sides. All edges at
it start in its component. []

Statements (1), (2) and (3) are proved in Lean for polygonal drawings of arbitrary graphs
(`lean/encoding`: `triangle_two_components`, `on_triangle_param`, `same_side_between`,
`crossing_changes_side`, `side_changes_across`, `corner_far_points_same_side`). (1) and (2)
together are also there as one statement, the parity rule `inside_iff_even_meetings`: for two
points of e off Γ, both are inside Γ or both outside if and only if e is on Γ at an even number
of points in between. (4), the step from these statements to the individual Boolean conditions,
and all of Section 3 are not formalised.

## 5. What the certified runs contain

`sweep_prove.py` and `prove.py` with the default `iv`: Condition A; Condition B for every edge r
of the graph; Condition C for every triangle of types i and v. Type e triangles and the link of
Section 6 are left out. Leaving conditions out can only make a formula easier to satisfy.

**The reduced set (`ip`, runs under `proofs/reduced/`).** Condition A;
Condition B for every edge r; and, for every triangle of type i only, this part of Condition C: a
colour for every vertex other than the corner vertex u, a colour for every crossing point of two
edges not in T, a start colour of its own for every edge that begins at u, and along every edge
not in T the colour changes exactly at its crossings with the sides of T. There are no type v
triangles, no equal colours beyond the crossing corners and no sector rule. Its necessity needs
only statements (1), (2) and (5) of Section 4. These are proved in Lean for polygonal drawings
(`lean/encoding/ThrackleCount.lean`): `VertexTriangle.parity` says that two points of an edge
outside T, both off Γ, are on the same side of Γ if and only if an even number of the three edges
of T are met in between at a point strictly inside their side; `vertex_off`, `crossing_off` and
`off_of_ne_par` say that the points which carry a colour are off Γ. Not formalised: reading the
individual Boolean conditions off that statement.
On the eleven small test graphs the reduced set loses no drawing and is exact on ten.

Result (2026-11-26, 13:12 to 18:25): with the reduced set every formula is still unsatisfiable,
for all 148 graph types on 5 to 14 vertices (296 formulas) and for `C8 v C8` and `C6 v C10`. Each
answer was accepted by `drat-trim` and by the Lean LRAT checker (`VERIFIED+LEAN` in
`proofs/reduced/nN/sweep_N_proofs.txt`; `proofs/reduced/lean_lrat.txt` for the two wedges). So
Theorem N is needed only in this form for the results of `BOUND.md`:

> **Theorem N'.** The data of a plane thrackle drawing satisfy Condition A, Condition B for every
> edge, and the parity conditions above for every triangle of type i.

Of Section 4 this uses (1), (2), (5) and the remark that an edge starting at the corner vertex u
stays in one component until its first crossing with a side; statements (3) and (4), type v
triangles and type e triangles are not needed. Section 3 (Condition B) is needed in full, and
without it the reduced set is too weak (Section 7): orders and the parity conditions alone (no
cuts, letters `ip`) have a solution for two triangles with a common vertex, although they still
exclude every type on 6 to 8 vertices. Condition B cannot be traded for more triangle conditions
either: orders and the full conditions of the type i triangles (no cuts, letter `i`, that is
with statements (3) and (4)) exclude every type on 5 to 10 vertices, but at about 15 times the
cost per additional vertex instead of 4.5 (`sweep_nocut.py`, results in `sweep_nocut.txt`).

The Boolean conditions are turned into clauses by `bexpr.py` (one auxiliary variable per
sub-expression; the sums in B2 use one Boolean per possible value). That translation is not part
of this specification; any correct one will do. It is covered by the same cross-checks as the rest.

## 6. Known gaps in the other direction

- Colours are not required to be constant along the continuation of a triangle's edge beyond a
  corner (only its far end is coloured).
- For an ear whose two corner vertices both have degree at least 3 the two sector colours are in
  fact equal; the default formula leaves them independent. For the tree made of an edge with two
  pendant edges at each end this admits 24 solutions that are not drawings. Option `l` adds the
  equality; with it the solutions were exactly the drawings in all 15 test graphs.

Neither matters for Theorem N.

## 7. Evidence that code and text agree

- On the graphs of `README.md` that have drawings (cycles, cycles with tails, graphs with several
  branch vertices), the number of solutions equals the number of drawings found by the exhaustive
  engine, for every rotation system.
- 3,620 random real drawings of 12- to 15-vertex graphs satisfy the conditions. The same data with
  all signs reversed is rejected whenever the graph has a vertex of degree 3 or more; in the nine
  test graphs that are plain cycles it is accepted, correctly, since it is the mirror image.
  The reduced set of Section 5 passes the same test (3,170 drawings of the 13- and 14-vertex
  types with one edge deleted, none rejected; `sample_check_all_13_ip.txt`, `..._14_ip.txt`).
- This text was written from the code on 2026-11-26; no discrepancy was found between the
  conventions of Section 3 (order of leg ends, clockwise order at the corners, the sign of the
  chord identity) and `chord_sat.build`.
- **Second implementation (2026-11-26).** An agent that was given only this file wrote its own
  encoder (`second/enc2.py`, different clause translation: unary counters for the sums in B2,
  direct parity clauses for C), plus its own exhaustive drawing enumerator and a direct checker.
  The eleven drawing counts it was given as targets (cycles, cycles with tails or pendant edges,
  and the 72 of Section 6) came out right on the first run and the encoder was not changed
  afterwards. It then found every one of the 239 formulas for the 111 graph types on 5 to 13
  vertices unsatisfiable (all rotation systems up to mirror image; CaDiCaL, and Glucose as well up
  to 12 vertices; no proofs were produced). On 2026-11-26 its formulas with the reduced set (its
  own patches) were sent through the proof pipeline by `second_prove.py`: 64 of 64 for 13
  vertices and 78 of 78 for 14 vertices are unsatisfiable and `VERIFIED+LEAN`
  (`proofs/second/`). Its report found no error in
  Sections 1 to 4; the readings it had to choose are now written into the text above. Files and
  logs are in `second/`.
- From the same report: the eleven target counts cannot detect an encoder that leaves out the type
  v triangles, the equal colours at crossing corners, or (since no target graph has a vertex of
  degree 4) the sector rule. My own cross-checks include degree-4 vertices. More to the point, the
  result does not depend on those parts: with type v, the equal colours and all sector information
  removed, i.e. with A, B and the parity conditions of type i triangles only, all 175 formulas up
  to 12 vertices are still unsatisfiable, at the same cost. Without B, the full C is still enough
  up to 9 vertices (ten times slower), but the reduced C is not (two triangles sharing a vertex
  become satisfiable).

Notes for implementers: legs at vertices of degree 1 occur in no condition; condition C never
mentions the signs, so the signs are constrained by B alone.
