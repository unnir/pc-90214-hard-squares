# PC-90214 research log

Recorded during the work. Intermediate claims and scripts describe earlier versions. The [paper](hard-squares.pdf) gives the final proof. The numbered records refer to [trace/](trace/README.md).

### 2026-12-17 12:09:43 UTC

I looked for an all-range proof on the statistical-mechanics problem PC-90214. No earlier solution issue in the Physics Commons index or all-state issue search (only the proposal #2211). Read the statement and the proposer's pinned square/reduction.md, square/finite.md, square/algebra.py and square/minus.json, from https://github.com/DelicateNorman/pc-open-questions-20261216/tree/a273f64d40f29fd4430cf1324846f724d16511a8/square. The range-eight result is a check on the analysis, not a basis for extrapolation.

I started with the decomposition into constrained creation and annihilation exponentials, equivalent to the proposer's Möbius transformation. Initial question: what can the endpoint letters of a word of maximal range be? A blocked exterior D can contribute both -U and -X through the raising conjugation. Treating only -U misses the known example. Work instead with both channels, separating the interior conjugation from the two boundary conjugations. Check against the two known charges at z=-1.

### 2026-12-17 12:32:51 UTC

Traces 001–002 check the exceptional charge and identify its two mixed endpoints. The isolated interpreter in 001 disabled the local import path. Trace 002 fixes that. For commuting Q write F=Z^-1 Q Z. Then F^t maps to (W Q W^-1)^t by the same conjugation, W=(-z)^number. At maximal width n the two-end equations at width n+1 appear to force every top mixed endpoint into a specific combination of DU, IU and IX (or transposes/reflections). Checking coefficients keeping D at both interior ends should give two rectangular equations on independent strings of lengths m=n-5 and m+2. The putative remaining obstruction is a pair of tall matrices L and R, written out in pencil.py. Their two inputs should coincide up to a nonzero proportionality constant if the top mixed coefficients are nonzero.

Traces 003–004 use numerical subspace iteration for the two orientations. The repeated survival at -z=1 and rapid decline elsewhere motivated a prefix approach. Traces 005–007 estimate which prefixes are compatible with the L boundary condition. The suffix conditions from R give overlapping linear constraints. Trace 008 tests disjointness of these subspaces for all nonzero parameters over three small fields through m=11. This is diagnostic only. A complete proof still has to justify the two-end reduction, rule out X at both ends and prove the obstruction absent uniformly over the complex numbers.

### 2026-12-17 12:48:25 UTC

Changed basis on the independent words: growth at the right boundary can be expressed using a=append 0, b=append 01, c=b-aa. With T the length-increasing first map after applying inverse-transpose incidence, its two parts obey T a=a T+alpha c T P and T b=alpha c T (P drops 0 on the right). This gives T c=-a T a. The pencil is T v=k b v. For a solution v with alpha nonzero and different from 1, the suffix is forced: v is proportional to (a(a-bP)+(1/alpha-1)b)r. This is worth proving directly, including very short inputs.

A separate arithmetic test is available. If |alpha| is less than one for a non-Archimedean norm, take a normalized pencil vector. The weighted subset incidence on the left has norm max_y |alpha|^|y| |v_y| by triangular inversion. On reducing, one gets a homogeneous initial form and a translation by two sites, so a nonzero leading form must be the empty word. The last-bit ratio rules this out. This would exclude nonunits, independently of numerical work.

Prefix test at a putative shortest terminal word: its underlying r must end in 0 since a pure 1 in the transformed prefix space would have a still shorter terminal preimage. This leaves an extension coefficient t which starts at alpha and appears to recur by t -> alpha*(t-1)/t. It may terminate on special algebraic parameters. Traces 009–010 explore simultaneous subspaces and the second orientation. NumPy's matrix products in trace 009 issued floating point warnings on this machine. All floating point tests are exploratory. Need an exact argument.

### 2026-12-17 13:14:37 UTC

Traces 011–013 implement a reduced tile basis to test the recursion. The initial prototype incorrectly assumed a particular subspace inclusion, then missed a zero-dimensional input. Both errors were corrected. The quotient test through degree 22 at several residues mod 101 produced extra short prefix intersections at alpha=2 but no simultaneous obstruction. Wrote the preliminary endpoint and trigonometric restrictions in reduction-notes.md and pencil-notes.md at 12:56–12:57 UTC, before encountering any earlier solver proof.

A new search of open and closed issues at 13:02:53 UTC located Yuteng Chen's submission #2312. Read https://github.com/Yuteng-Chen/openrsi-physics-solutions/tree/5de614367163271bd99b555b11958981e3ada466/PC-90214 including README.md, all-ranges.md, units.md, NEWTON.md and the research log. It gives the same underlying path equation up to invertible changes of coordinates, the algebraic unit restriction, the positive-axis exclusion and exact finite computations through range 42. Our trigonometric restriction is different. Combining it with Chen's array identities should remove all but a fixed finite set of conjugacy classes, since the free part of each array is a hard-core graph of degree at most four. The remaining small orders need further work. Trace 014 examines Chen's three matrix recurrences, their invariant row spaces, and a possible obstruction from expanding ranks.

### 2026-12-17 13:38:04 UTC

Trace 015 checks the remaining cyclotomic orders using exact polynomial arithmetic. The answer is 5,7,9,12,30, 14 activities over all conjugates. A normal form on words of weights three and five gives a small matrix P T on prefixes. Trace 016 checks its recursion in finite fields. It is an exploratory route to the remaining cases. Trace 017 installs python-flint into a local temporary Python environment. Traces 018–019 replay the Zhang–Cui certificate and Chen's exact checks through range 42, after a missing python-flint import in plain Python.

To extend the finite theorem, I changed the sweep in Chen's array method to d=3i−t. The two edges to the next diagonal hit positions i and i+1. The mask of blocked positions avoids 010, allowing a compressed state list and incremental transfer one vertex at a time. Traces 020–022 benchmark the sweep and compare 420 values with the upstream integer polynomial code, with all 420 equal modulo 181. Traces 023–025 cover j=5 through 90 for five residues. The only two zero obstructions were j=26,64 at residue 79. Both are nonzero using the other root 136. Trace 024 also checks for memory and undefined-behavior diagnostics in the smaller lengths. Trace 026 independently tests the endpoint table with dense matrices at interval lengths six through nine for 11,184 combinations of inputs and sectors. Trace 027 verifies all 430 length/order pairs. The new maximum range covered for all allowed activities is 100. This uses the proposed model's finite base, Chen's polynomial and graph identity, and our all-range trigonometric restriction and new diagonal transfer. The unbounded question remains at 14 activities above this range.

### 2026-12-17 13:44:00 UTC

New angle on Chen's block lifts. Consider the smallest candidate row spaces Y starting with the full initial pair, and at each lifting step with rows X R and (X E,0). On their duals use maps i(v)=(v,0) and j(v)=(v,-v) modulo the annihilator. The kernel of j is exactly the joint kernel of Q=C-D/z and E. On the next level, E' acts by j[C,D/z] and Q' by i[C−(1+1/z)E,D/z]. Thus if i,j inject, for z different from -1 the common kernel is zero at the next level as well. This controls the zero eigenvalue. The remaining obstruction to the row-space induction is a nonzero common eigenvalue of Q and E with the same eigenvector. The ranks of E and E^2 can differ on the exceptional orbits so this needs more than checking rank.

### 2026-12-17 13:47:57 UTC

An exact descent on physical operators looks more promising than formal rank checks. In Chen's notation set L=A, M=B, C=LP, D=L−C, E=L−M, Q=C−D/z. Any loss of injectivity of the zero-slice map on successive invariant column spaces would first require a prior physical vector f with Q f=E f=λ f for nonzero λ. Its slice difference must be pure last one. Substituting x=(a,b), a=(c,d), b=(e,0) gives D a=λ a, C a=L b, M a=λ b, M b=0 and e=c, so C c=0 and z L d=λ c, z M d=λ d. This leads three widths down to C s=ρ s, L² s=M L s=0 and then L g=ρ g, (L+zM)² g=0 one more width down. This is a new simpler candidate obstruction to exclude. The joint kernel of L,M,C on a full physical path is zero directly by slicing.

### 2026-12-17 13:56:25 UTC

Audited the prefix descent and the short lengths. Trace 028 shows why the plain, unprefixed three-array obstruction alone cannot start at j=3. Instead I wrote an independent finite-field rank calculation for the actual tall pencil. The rows with final two bits 00 give a square map K, and the residual R must annihilate every K-power applied to a solution. Trace 029 verifies full column rank through m=9 (range 14) by reductions at a root of each of the five cyclotomic polynomials, with at most four block rows. The unbounded restriction at m=4,5 needs no array argument because there can be no trigonometric order above four at those lengths. This avoids dependence on a second finite-rank certificate beyond the proposed through-eight computation.

### 2026-12-17 14:06:56 UTC

Wrote proof.tex and a review PDF with pages for the independent endpoint calculation, cyclotomic descent, direct valuation test, Chen's reductions, the bounded-degree exclusion and rank checks. Reviewed the MIT 18.785 (Fall 2021) course notes, Lectures 2 and 5, for the valuation fact. Rechecked open issue status. I also tested a larger family of physical eigenvector obstructions for the lift, tried the common invariant space of L and LP, and inspected the three-matrix determinant in small fields. Degeneracies at some candidate residues preclude a simple full-rank induction. These tests are exploratory. They are not assumptions in the paper.

The verification directory now has a portable diagonal replay with 64-bit arithmetic for the final polynomial, and also columns.py. The independent column sweep uses all vertically independent sets and exact integer counts with just a final reduction. It matches 135 values at j=5 through 13 (trace 031).

### 2026-12-17 14:26:46 UTC

Trace 030 completed successfully. Full recompilation and replay of all 432 archived rows matched, including the 1,296 component array sums. Independently, the three-by-three block system for a candidate free-prefix obstruction is exactly square. Next test its determinant as a polynomial, to see whether its zeros are confined to 0,1,2.

### 2026-12-17 14:29:52 UTC

New proof route. Trace 032 finds many unrelated factors in small free-prefix determinants. I returned to the shifted-overlap triple of Chen and reversed the direction of its construction. On the physical path use F=(L,M) and embeddings i(x)=(x,0). Given a nonzero invariant space, the span of both last-bit slices is invariant at one shorter length. In the upward direction the candidate minimal space is W_1=C^2, W_{k+1}=F W_k+i C W_k. The key is whether the shortest C-invariant span of (L+zM) W_k is all of W_k. This is equivalent to excluding a common row obstruction u C=lambda u, u(L+zM)=0. At zero eigenvalue use C im L=im C. At nonzero eigenvalue slicing seems to force a common row eigenvector of all three operators two steps below. This would give a proof for arbitrary ranges without the array computation. Checking each implication now.

### 2026-12-17 14:30:43 UTC

Minimal spaces W on the physical path carry a simple triple. A nonzero invariant space at level k+1 yields a nonzero invariant space below via both slices, since C b=L b for the last-one slice b. It thus contains F W_k as well as (C S,0), for S its sum-coordinate projection. This projection contains (L+zM)W_k and is C-stable. At the canonical level, W_k is irreducible and im C is contained in im L and equals C im L. To prove cyclicity of L+zM under C, a nonzero common left obstruction at k+1 reduces first to common row eigenvalues λ,−λ/z for L,C at level k. If k>1 this reduces once more to a common left eigenrow for all three at k−1, impossible. The zero eigenvalue contradicts C im L=im C instead. Thus W_{k+1} surjects W_k. The first three dimensions are 2,2,2 then 3 at 4 if z is nonzero and different from −1. At levels 1,2 the initial Chen A is invertible but L is singular, and at level 3 C has rank one so z=−1/2 would be necessary whereas M has nonzero trace there. For m=4 instead L_2 f=μ f forces f constant, contradicting the terminal relation. This appears to exclude all ranges and complex activities in the question.

### 2026-12-17 14:31:29 UTC

Simplification. No eigenvector induction is needed. Write s_t(a,b)=a+t b. Prove (L+tM)W+CW=W for every t≠0, equivalently s_t W_next=W. At a new level the summands are (F+t i C)W and F L W, since the first projection of W_next is LW. As C L W=C W, subtraction gives i C W, then F W. Moreover (L_next+z C_next)W_next=F(1+z)s_{z/(1+z)}W_next=F W=L_next W_next. Thus C_next(L_next+z M_next)W_next=F(L+z C)W=F L W=C_next W_next. At level one all identities hold directly. Any nonzero invariant space upstairs must contain F W by slices and i C(L+zM)W by applying M_next to F W. These span the canonical space. This is purely constructive for every z≠0,−1.

### 2026-12-17 14:32:40 UTC

Audited the three matrix identities for k=2, the shortest terminal formulas at m=4,5 and the row-space calculation. Read the rest of Chen's hard/bridge.md and hard/end.md at pinned commit 5de614367163271bd99b555b11958981e3ada466 for an independent comparison with the two-ended reasoning. Chen's #2312 is now accepted with the status AI-checked. No further solution listed. Our intended main theorem no longer needs a numerical range check or the cyclotomic descent. Testing if the small bases can also be handled entirely on paper.

### 2026-12-17 14:35:10 UTC

A fully elementary base case appears possible. Trace 033 checked each endpoint channel directly for total lengths 4 through 9. At length 5, K_L,K_R project the same interior column bit and commute. The two retained D transport at n=4 has one intervening site, so the two forced column zeros coincide. At n=5 the square cores have m=0 and the pencil is inconsistent except at z=−1. For n=6,7,8 the suffix-01 equation forces a constant on initial-zero words and the last-bit relation rules it out. At n=3 no p,p',d can occur since these would require DD neighbors. Widths one and two follow from the three length-three outputs UDU, UIX and XIU. These checks will allow a self-contained proof that does not invoke any finite-rank certificate.

### 2026-12-17 14:40:01 UTC

Complete first self-contained manuscript in release/proof.tex. Tectonic typeset 15 proof pages, with a width issue in (8) corrected by using two rows. Replaced the earlier partial-result PDF in the draft materials. The new proof uses only the word calculus and a direct induction on invariant subspaces, and gives the single-circumference consequence already suggested by the proposers' threshold. Checking the published signs and the inductive step independently.

### 2026-12-17 14:46:37 UTC

Switched to a standard arXiv-style article in LaTeX with Numaro.tech as the author. All 11 pages reviewed as rendered images. Began formal verification of the key invariant subspace theorem using Lean 4.33.1 and Mathlib. The checker has accepted the downward slice argument, monotonicity via the map s_z, the base identities and the induction for all local preimages. Next check the three independent columns at length four and the passage to an arbitrary path.

### 2026-12-17 14:47:36 UTC

Lean now accepts the full dimension bound invariant_lower_bound including all path lengths at least four. I checked the first three levels for a shorter unified ending. Each core contains x ≠ 0 with Cx=0 and some y with M²y ≠ 0. In (8) the lower diagonal entries of the C and M actions are −zu and u, with u=μs. Hence (C+μI)(C+zuI)=0 and M²=uM on the invariant columns. This is inconsistent with those two witnesses. Adding this check for all path lengths in Lean.

### 2026-12-17 14:49:51 UTC

Breakthrough while formalizing the vector equation. Trace 034 verifies the two-column theorem in Lean using only the standard axioms. To formalize the terminal steps I first removed the forced initial zero in a, setting k=m−1 and v(y)=a(0y). For the three suffixes x=0s00,0s10,0s01 in (5), the left side is precisely (L_k v,M_k v,C_k v), since the initial zero in the input gives overlap s_(i+2) y_i. The right side gives −z μ v, 0, μ v. So the original path equation already yields an invariant LINE. The two-column reductions and the dimension jump at four are unnecessary. It suffices to show every nonzero invariant space has dimension at least TWO at every length. This shortens and strengthens the proof. Rechecking the identity directly.

### 2026-12-17 14:55:07 UTC

The direct suffix test in trace 035 agrees on 100,650 overlap comparisons for lengths 1 through 10 (summed counts checked separately). Rewrote the manuscript to 9 pages and replaced the longer dimension-three calculation with the no-line theorem. Lean checks the no-line theorem in PathLemma.lean, then checks the universal path equation in Pencil.lean with the transfer built recursively on all binary arrays and the legal subspace enforced. The kernel reports just propext, Classical.choice and Quot.sound. The cycle-to-path part remains a written proof.

### 2026-12-17 14:58:09 UTC

One more simplification. No complex eigenvalue argument is necessary. For any space A with S_m A contained in U_m A, we can work with u that are the images on the right, or use equality S_m A = U_m A directly as obtained from the two transported matrices. In the equality case every element of A vanishes on an initial one. Removing the initial zero yields a common invariant subspace H with M H = 0 and (L+z C) H = 0. If nonzero it contains W, but (L+z C)W=LW and CW ⊂ LW then force all three maps to kill W, contradicting (3). This dimension-free argument even works over a field that is not algebraically closed.

### 2026-12-17 14:59:22 UTC

One step further in Lean. Implemented the direct equal-images version over arbitrary fields as a separate file. Redacted the early research trace, retaining the searches, errors, experiments, intermediate proof versions and decisive observations with their timestamps. Checked the current submission template and problem history. No later issue on PC-90214 found besides #2312.

### 2026-12-17 15:01:32 UTC

The Lean theorem equal_images compiled with only the three standard axioms. Added the alternate proof over arbitrary coefficient fields at the end of the manuscript. Trace 036 verifies 11,392 endpoint channels, 2,142 retained-site calculations and 1,088 insertion comparisons on all corresponding interior basis words. Trace 037 independently verifies 100,650 suffix entries and 87,838 entries of the incidence-to-transfer identity after cancelling the common column monomial in each test.

### 2026-12-17 15:05:16 UTC

Final commands are in traces 039–040. Lean recompiled PathLemma, Pencil and Images into a new temporary directory with warnings as errors. All axiom reports contain only propext, Classical.choice and Quot.sound. Independently assembled both orientations of Zhang and Cui's charge and the untransformed cycle transfer at circumferences 11 and 15. Both commutators vanish at activity −1 and fail the control at +1. The checks use 199 and 1,364 allowed rows. The manuscript has been typeset with Tectonic and reviewed after rendering. No external verdict for the present theorem is implied.

### 2026-12-17 15:11:25 UTC

Strengthened the last scalar conclusion. Trimming and collecting works on every cycle with N ≥ 3 and N > r. Orbit independence is only needed on the one large cycle used to force the coefficients to vanish. I revised the theorem and last paragraph of the proof and reviewed all nine pages after running `tectonic -o tmp/pdfs --keep-logs release/proof.tex`.

For the known exceptional example I wanted a direct check at every circumference, independent of the transformed word calculus. I downloaded Zhang and Cui's minus.json again from revision a273f64d40f29fd4430cf1324846f724d16511a8 and compared it byte for byte with the original input. For disjoint rows the local commutator is a potential difference on a graph with 239 vertices and 577 edges. For overlapping rows I fixed a common occupied site and checked all 4,096 length-eleven patches around it. Omitting the UDIUD term caused the potential check to fail. The same full-row calculation as in trace 040 covers the remaining sizes 6 through 10. Trace 041 records all the integer checks on the final files. These controls concern the previously known examples. The new exclusion proof does not depend on them.
