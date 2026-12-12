# Extremal graphs for the hitting time index

**A computer-assisted proof of the lollipop conjecture**

12 December 2026  /  Working paper, pending independent review

**Abstract.** For a connected simple graph, sum over all unordered pairs of vertices the larger of the two directed mean hitting times. We give a computer-assisted proof that for every order $n\ge6$ the unique maximizer up to isomorphism consists of a clique and a single path attached to it. We give an integer formula for the optimal clique size. The proof compares an arbitrary block tree with a path, then averages the resulting losses with weights given by the cycle ranks of the blocks. This reduces the problem to a quadratic bound associated with a single block. The computations use exact arithmetic. Appendix A gives a separate computation-free argument for all $n\ge10\,001$. Selected parts of the argument have also been checked in Lean.

## 1  The problem and the result

Let $G$ be a finite connected undirected simple graph on $n$ vertices and $m$ edges. Write $H(u,v)$ for the expected number of steps a simple random walk started at $u$ takes to reach $v$ for the first time. Define
$$
M_H(u,v)=\max\{H(u,v),H(v,u)\},\qquad
HT(G)=\sum_{\{u,v\}\in\binom{V(G)}2} M_H(u,v).
$$
Thus $HT(G)/\binom n2$ measures mean delay when one samples an unordered pair uniformly and takes the slower direction in expectation. Let $L(n,p)$ be the graph obtained by attaching a path of $t=n-p$ edges to a vertex of the complete graph $K_p$.

[Palacios, Tamura, Wiberg and Petojević, Section 3](https://arxiv.org/pdf/2611.34295#page=9), observed that $HT(L(6,4))=224>223=HT(P_6)$ and tested global optimality of lollipops through order ten. They left the higher orders open. The [AFTD project, OP-2435](https://rainwangphy.github.io/aftd-platform/blog/2026-12-05-op-2435/), reports the leading quintic term and an additive $2n^4$ bound on the loss from restricting to lollipops. [Eriksson, Sections 2 and 3](https://airr.science/papers/ARR-2026-05T59Z1S1H880ATK/versions/v2/), also discusses exact lollipop hitting times, the asymptotic clique fraction and the leading constant for the global maximum. We derive the required formulas independently. Our goal is an exact comparison and an equality characterization at each order.

**Theorem.** For every integer $n\ge6$, the unique maximizer of $HT$ up to isomorphism is $L(n,p_*)$. Set
$$
a=\frac{1+\sqrt{21}}{10},\qquad k=\lfloor an\rfloor,
$$
$$
g(n,p)=2n^3(p-1)+n(-12p^3+6p^2+10p+2)
       +10p^4-4p^3-7p^2-11p-12.
$$
The optimal clique size is
$$
\boxed{p_*=k+\mathbf 1_{\{g(n,k)\ge0\}}.}\tag{1}
$$
The maximum value is given by (3). Compute $k$ by integer division of $n+\lfloor\sqrt{21n^2}\rfloor$ by 10.

### Outline

1. Assign a path budget to each branch of a rooted block tree. A superadditivity inequality absorbs the contributions of pairs in different branches.
2. Charge the loss caused by each nonbridge block against that budget. Averaging the losses per unit of cycle rank leaves one block to consider. Its bound is a concave quadratic in the total cycle rank of the graph.
3. Derive resistance estimates for this block. Bound small blocks by a finite exact recursion and a uniform estimate for long exteriors. For large blocks certify polynomial signs on closed boxes and compare directly with a clique in the remaining region.
4. Show that the only possible extremizers have a single clique block and that any branching outside it causes strict loss. Optimize the resulting lollipop score by first differences.

Throughout, $N=n-1$, $C(j)=j(j-1)/2$ and $L=m-N$ is the cycle rank. We use $L(n,p)$ with two arguments for the graph.

## 2  Hitting times and effective resistance

Give every edge unit resistance. For distinct $u,v$, let $\phi$ be the potential produced by a unit current from $u$ to $v$ with $\phi(v)=0$, and let $R=R(u,v)=\phi(u)$. Write $\mathcal L$ for the Laplacian and $d_i$ for the vertex degrees. The first-step equations give $(\mathcal L H(\cdot,v))(i)=d_i$ for $i\ne v$. Pair these equations with $\phi$ and use $\mathcal L\phi=e_u-e_v$ and symmetry to get
$$
H(u,v)=\sum_i d_i\phi_i,\qquad H(u,v)+H(v,u)=2mR .
$$
For the second identity use the reversed potential $R-\phi$. In particular, if $uv$ is a bridge and its deletion leaves $e$ edges on the $u$ side, then $H(u,v)=2e+1$.

**Lemma 1.** If there are $b$ edge-disjoint paths from $u$ to $v$, then
$$
\min\{H(u,v),H(v,u)\}\ge b^2 R(u,v)^2 . \tag{2}
$$

**Proof.** The maximum principle gives $0\le\phi_i\le R$. For $e=ij$ write $w_e=\phi_i+\phi_j$ and $s_e=|\phi_i-\phi_j|$. Then
$$
\sum_e w_e=H(u,v),\qquad
\sum_e w_es_e^2=\sum_{ij\in E}(\phi_i^2-\phi_j^2)(\phi_i-\phi_j)
 =\sum_i\phi_i^2(\mathcal L\phi)_i=R^2.
$$
On each path the sum of $w_es_e=|\phi_i^2-\phi_j^2|$ is at least $R^2$. Summing over the edge-disjoint paths gives $\sum_e w_es_e\ge bR^2$. Hence
$$
0\le\sum_e w_e(1-bs_e)^2
=H(u,v)-2b\sum_e w_es_e+b^2R^2\le H(u,v)-b^2R^2 .
$$
Reverse the terminals for the second direction. $\square$

Let $K(G)=\sum_{\{i,j\}}R(i,j)$ be the Kirchhoff index. Use (2) with $b=1$ and Cauchy-Schwarz to obtain
$$
HT(G)\le 2mK(G)-K(G)^2/C(n).
$$
This quadratic increases on $0\le K(G)\le W(P_n)=(n^3-n)/6$, since $m\ge n-1$. Here $W$ is the sum of graph distances over unordered pairs. Sending current on a shortest path gives $K(G)\le W(G)$. Passing to a spanning tree can only increase $W$. Deleting a leaf from a tree of order $n$ costs at most $C(n)$ in the sum, since the $j$th smallest positive distance from that leaf is at most $j$. Induction gives $W(G)\le W(P_n)$.

### The lollipop value

Put
$$
S_j=\sum_{i=1}^j i(n-i)=\frac{j(j+1)(3n-2j-1)}6,\qquad
Q_j=\sum_{i=1}^j(2i-1)i(n-i).
$$
For $p=h+1$, $t=n-p$ and $m_0=C(p)+t$, if $C(p)-t+1\ge2t/p$ then
$$
Z(n,p)=HT(L(n,p))=2m_0 S_t-Q_t+hC(p)+t h^2+\frac{t h(p+2)}p .\tag{3}
$$
Indeed, the bridge with $i$ vertices beyond it costs $2m_0-2i+1$ outwards and $2i-1$ inwards, a difference of at least $2(C(p)-t+1)$. Within the clique, a trip to the attachment vertex costs $h$, the reverse costs $h+4t/p$, and a trip between two other distinct vertices costs $h+2t/p$. These values follow from the potential calculation in Section 8. A single bridge thus compensates for any opposing difference in the clique. We may take every pair meeting the tail in the outward direction. Summing gives (3). Even if the orientation condition fails, the expression on the right is a lower bound.

## 3  A comparison for merging branches

For fixed $n,m$ put
$$
T_j=\sum_{i=1}^j(2\min\{i,n-i\}-1)i(n-i),\qquad
P_j=2m S_j-T_j .
$$
By symmetry $S_N-S_h=S_{N-h}$ and $T_N-T_h=T_{N-h}$. A bridge separating $i$ vertices from $n-i$ vertices has both directional costs at most $2m+1-2\min(i,n-i)$, since the two sides are connected. There are $i(n-i)$ pairs using the bridge. Its total contribution is bounded by $P_i-P_{i-1}$.

For positive $a,b,c$ summing to $N$, let
$$
c_n=\max_{a,b,c}\frac{T_{a+b}-T_a-T_b}{abc}.
$$
The numerator equals $T_N-T_a-T_b-T_c$ and is symmetric. Since $S_{a+b}-S_a-S_b=abc$, whenever $4m\ge3c_n$ we have
$$
P_{a+b}-P_a-P_b\ge\frac{2m}{3}ab(N-a-b) . \tag{4}
$$
If one of $a,b,c$ vanishes, (4) holds by symmetry or definition. Iterating gives, for nonnegative integers $z_i$ with sum $z\le N$,
$$
P_z-\sum_i P_{z_i}\ge\frac{2m}{3}(N-z)\sum_{i<j}z_i z_j.
$$

**Applicability.** Suppose $n\ge11$ and $HT(G)$ is at least the largest value attained by a lollipop satisfying the orientation condition in (3).

- For $11\le n\le25$, compute $c_n$ exactly. If $m=N$ or $4m<3c_n$, the quadratic bound of Section 2 at $K=W(P_n)$ is strictly below an attained value in (3). See the function merging in proof/finite.py.
- For $n\ge26$ use $c_n<2N$, which holds for all $n\ge11$. By symmetry take $c$ largest. Then $a,b\le N/2$, so $T_a=Q_a,\ T_b=Q_b$. Using $T_{a+b}\le Q_{a+b}$ and the closed form for $Q_j$ gives
$$
T_{a+b}-T_a-T_b\le Q_{a+b}-Q_a-Q_b
 = ab\big(2c(a+b)+ab+n\big)<2Nabc .
$$
The strict inequality follows from $ab\le c^2$ and $c^2\ge N^2/9>n$. In particular $m>3n^2/(2N)$ implies $4m>3c_n$.
- For $m\le3n^2/(2N)$ we have $HT(G)\le2m S_N\le n^3(n+1)/2$. An attained lollipop score exceeds this by direct comparison in proof/finite.py for $26\le n\le144$, and by (14) for $n\ge145$.

In the remaining cases $L>0$ and (4) holds. Section 6.2 deals with the small orders separately.


## 4  Losses on the block tree

Regard each bridge as a block of its own. All other blocks are maximal 2-vertex-connected subgraphs. The incidence tree has one node per original vertex and one per block, with incidence as adjacency. For a nonbridge block $B$ set
$$
p=h+1=|V(B)|,\qquad \ell=|E(B)|-h,\qquad A=C(h)-\ell,\qquad t=N-h .
$$
Then $A=C(p)-|E(B)|$ is the number of missing edges and $1\le\ell\le C(h)$. A bridge has $h=1,\ell=0$. Adding blocks in order from a root vertex adds $h$ new vertices for each block. Thus $\sum h=N$ and $\sum\ell=L$. For each block,
$$
\ell\le L\le\ell+C(t),
$$
since $\sum_i C(h_i)\le C(\sum_i h_i)$.

### 4.1  A local estimate

Let $K_B$ be the Kirchhoff index of $B$, $D_B=\max_i\sum_j R_B(i,j)$ its largest resistance row sum, and $M_B=\max_{i,j} R_B(i,j)$ its resistance diameter. We use $K,D,M$ to denote upper bounds for these quantities. Resistance between vertices of $B$ is unchanged in the full graph because the potential is constant on any subgraph attached at a single vertex. Hitting times do include the cost of excursions outside the block.

On removing the block node $B$ from the incidence tree, write $1+z_i$ for the number of original vertices in the component of its vertex $i$. Thus $\sum z_i=t$. Between two given endpoints, the successive cut vertices on the unique block route must be visited in order. By the strong Markov property, each directed hitting time is the sum of its successive segment times, all computed in the full graph. The maximum in the two directions is at most the sum of the segmentwise maxima. A segment $i,j$ in $B$ is used by $(1+z_i)(1+z_j)$ pairs.

The minimum degree in $B$ is at least $\delta=\max(2,h-A)$. Each directed segment time between distinct vertices of $B$ is at least $\delta$. Fix $j\in B$ and minimize $H(i,j)$ over the other vertices of $B$. Write $H=H(i,j)$ and let $r$ be the degree of $i$ in the full graph. A neighbor outside the block must return to $i$ before hitting $j$, so its hitting time is also at least $H$. Only the target itself may have smaller hitting time among the neighbors. The first-step equation gives $rH\ge r+(r-1)H$, hence $H\ge r\ge\delta$.

Expand the multiplicity into constant, linear and quadratic terms, and use $M_H(i,j)=2mR_B(i,j)-\min\{H(i,j),H(j,i)\}$. The block contributes at most
$$
E_B+2mM\sum_{i<j}z_i z_j,\qquad
E_B=2m(K+tD)-d,\qquad d=\delta(C(p)+th). \tag{5}
$$
For an exact value $A>0$ we can use the stronger deduction
$$
d=\max\left\{\delta C(p),\ \delta |E(B)|+\frac{4(K-h)^2}{A}\right\}
 +t\max\left\{\delta h,\ \frac{4D^2}{h}\right\}. \tag{6}
$$
Indeed, Foster's identity $\sum_{ij\in E(B)}R_B(i,j)=h$ follows by summing $(e_i-e_j)^T\mathcal L^+(e_i-e_j)$ over edges to get $\operatorname{tr}(\mathcal L^+\mathcal L)=h$, where $\mathcal L^+$ is the block Laplacian pseudoinverse. In the constant term deduct at least $\delta$ per edge and use (2) with $b=2$ and Cauchy-Schwarz on nonedges. For each linear term apply the same argument to all $h$ entries in its row. Using upper bounds for the actual sums in the subtractions is justified by monotonicity of $2mK-4(K-h)^2/A$ on $[h,h+Ap/4]$ and of $2mD-4D^2/h$ on $[0,hp/4]$, since $m\ge p$. The verifier checks both ranges.

### 4.2  Absorbing cross terms

Any two vertices in a 2-connected block lie on a common simple cycle. Two arcs of lengths $a,c-a$ in parallel give resistance $a(c-a)/c$, so
$$
M_B\le\frac{\lfloor p^2/4\rfloor}{p}\le h/3 .
$$
For the second inequality check $p=3$ separately and use $p/4\le(p-1)/3$ otherwise. We use the cycle bounds of [Sun, Yang and Xu, Theorems 2.6 and 2.9](https://arxiv.org/pdf/2504.20448#page=6),
$$
K_B\le(p^3-p)/12,\qquad D_B\le(p^2-1)/6.
$$
For completeness, choose a longest cycle through a fixed vertex $i$, of length $c$. The vertices of that cycle contribute at most $\sum_{j=1}^{c-1}j(c-j)/c=(c^2-1)/6$ to the row at $i$. Each other vertex lies with $i$ on a cycle of length at most $c$, so the full row is at most $(c^2-1)/6+(p-c)c/4\le(p^2-1)/6$. Sum over rows and halve. We always cap $K,D,M$ by these bounds. Since $S_h=(p^3-p)/6+tC(p)$,
$$
B_0:=S_h-K-tD\ge S_h/2 .\tag{7}
$$

**Lemma 2.** Under (4) we have
$$
HT(G)\le P_N-\sum_{B\text{ nonbridge}}(P_h-E_B) .\tag{8}
$$

**Proof.** Root the incidence tree at any original vertex. We show that a downward branch with $y$ original vertices besides its attachment has total segment contribution at most $P_y$ less the sum of the nonbridge losses $P_h-E_B$ within it. At a vertex use (4) to merge its child blocks. A bridge with $z$ descendants below its child vertex costs at most $P_{z+1}-P_z$.

For a nonbridge block let $z_1,\dots,z_h$ be the descendant counts at its nonparent vertices and let $z=\sum_{i=1}^h z_i$. The outside count at its parent is $N-h-z$. By (4) and its iterated form,
$$
\begin{aligned}
P_{h+z}-P_h-\sum_{i=1}^hP_{z_i}
&\ge\frac{2m}{3}\left[hz(N-h-z)+(N-z)\sum_{1\le i<j\le h}z_i z_j\right]\\
&\ge 2mM\left[(N-h-z)z+\sum_{1\le i<j\le h}z_i z_j\right].
\end{aligned}
$$
Here $N-z\ge h\ge3M$. This pays for every quadratic term in (5). Induction up to the root gives (8). $\square$

### 4.3  Reduction to four integers

The loss $P_h-E_B=2mB_0-T_h+d$ is nonnegative because $2NB_0\ge NS_h\ge T_h$. Write the right side of (8) as an average with weights $\ell/L$. At least one nonbridge block satisfies
$$
HT(G)\le V_{h,\ell}(L):=2(N+L)S_N-T_N-
  \frac L\ell\left[2(N+L)B_0-T_h+d\right].\tag{9}
$$
Only $N,h,\ell,L$ remain once the local resistance bounds are supplied. The number of blocks and their shapes no longer occur explicitly.

Write $u=L-\ell\ge0$. One may set $d=0$ when a coarser estimate suffices. Expanding the quadratic in $u$ gives
$$
\begin{aligned}
V_{h,\ell}(\ell)&=2(N+\ell)(S_N-B_0)-T_t-d,\\
V_{h,\ell}(\ell+u)&\le V_{h,\ell}(\ell)+2u(S_N-2B_0)-2B_0u^2/\ell,\\
V_{h,\ell}(L)&\le V_{h,\ell}(\ell)+\frac{\ell}{2B_0}(S_N-2B_0)_+^2 .
\end{aligned} \tag{10}
$$
The second line uses $2NB_0\ge T_h-d$. The last maximizes over real $u\ge0$, with $y_+=\max(y,0)$.


## 5  Resistance estimates

This section gives the estimates implemented in proof/resistance.py. In addition to the cycle bounds, Foster's identity gives $K_B\le h+A M_B$, and summing row entries gives $D_B\le hM_B$.

### 5.1  Short cycles through specified terminals

**Lemma 3.** A 2-connected block of minimum degree $d_0$ satisfies
$$
M_B\le\frac32+\frac{A}{2h},\qquad
M_B\le\max\left(1,\frac{p-2d_0+5}{4}\right). \tag{11}
$$
**Proof.** For any $u,v$, take a shortest cycle containing both and denote its length by $c$. Number the vertices along each of the two arcs from $u$ to $v$ by distance along the arc. A chord cannot shorten either arc. Thus each chord joins interior vertices of different arcs, with coordinates $(i,j)$. Given chords with $i<i'$ and $j>j'$, switch the two tails at the chords to obtain two internally disjoint paths of combined length $c+2-(i'-i)-(j-j')$. Minimality forces $(i'-i)+(j-j')\le2$. At most two chords have any prescribed $i+j$. There are at most $2(c-3)$ chords.

A vertex off the cycle has at most three neighbors on each arc. Otherwise a subarc of at least three edges could be replaced by a two-edge path. It follows that
$$
|E(B)|\le C(p-c)+6(p-c)+3c-6.
$$
For $c\ge6$ this implies $A\ge h(c-6)/2$, with slack at least $3+(p-c)(c/2-3)$. The inequality holds trivially for $c<6$. Use $R(u,v)\le c/4$ for the first bound.

If the terminals are adjacent or have two common neighbors, $R(u,v)\le1$. Otherwise each has exactly two neighbors on the cycle, and together they have at least $2d_0-5$ distinct neighbors outside it. Thus $c\le p-2d_0+5$. $\square$

### 5.2  A complement estimate

For a connected graph of order $p=h+1$, suppose its complement has $A$ edges and maximum degree at most $k$. If $A<h$, the following are valid upper bounds.
$$
\begin{aligned}
K &\le h+\frac{2A}{h-A},\\
D &\le \frac{2h}{p}+\frac{pk+2A}{p(h-A)},\\
M &\le\frac2p+\frac{\min\{A+3,2k+2\}}{p(h-A)} .
\end{aligned} \tag{12}
$$
For $A=0$ the second term of the last bound can be set to zero. We also use $M\le2/(h-A)$.

To see this, let $\overline{\mathcal L}$ be the complement Laplacian. Each component in the complement has at most $A+1$ vertices, so comparison with a complete graph gives $\lambda_{\max}(\overline{\mathcal L})\le A+1$. On the zero-sum subspace $\mathcal L=pI-\overline{\mathcal L}$. Comparing the inverse one eigenvalue at a time gives
$$
\mathcal L^+\preceq\frac1p\left(I-\frac{\mathbf1\mathbf1^T}{p}\right)
      +\frac{\overline{\mathcal L}}{p(h-A)} .
$$
Use $K=p\operatorname{tr}\mathcal L^+$ and the row sum $p(\mathcal L^+)_{ii}+\operatorname{tr}\mathcal L^+$ for the first two estimates. On $e_i-e_j$ the complement quadratic form equals the sum of the two complement degrees plus twice the indicator that $ij$ is a missing edge. This is at most $\min(A+3,2k+2)$.

The function basic takes the minimum of the cycle estimates, the first part of (11), (12) with $k=A$, and the two bounds at the start of Section 5. These bounds apply simultaneously when the actual number of missing edges is at most $A$. If $A\ge h$, the contribution from (12) is replaced by the trivial path bounds $S_{p-1}^{(p)},C(p),p-1$, with the superscript indicating the total order.

### 5.3  Deleting a vertex

To sharpen some of the local comparisons we use two mutually recursive estimates. For a general connected graph of order $q$, let $u=q-1$, let $\lambda>0$ be its cycle rank and put $S_r^{(q)}=r(r+1)(3q-2r-1)/6$. Consider all
$$
2\le r\le u,\qquad \max(1,\lambda-C(u-r))\le b\le\min(C(r),\lambda).
$$
Use $K_{r,b},D_{r,b},M_{r,b}$ for bounds on 2-connected blocks of order $r+1$ and rank $b$. Then the general connected graph satisfies
$$
\begin{aligned}
K &\le S_u^{(q)}-\lambda\min_{r,b}\frac{S_r^{(q)}-K_{r,b}-(u-r)D_{r,b}}{b},\\
D &\le C(q)-\lambda\min_{r,b}\frac{C(r+1)-D_{r,b}}{b},\\
M &\le u-\lambda\min_{r,b}\frac{r-M_{r,b}}{b}.
\end{aligned} \tag{13}
$$
For the first inequality repeat the induction of Lemma 2 with resistance for the segment cost and $S^{(q)}$ for the path budget. Resistance adds at a cut vertex and $S_{a+b}^{(q)}-S_a^{(q)}-S_b^{(q)}=ab(u-a-b)$ pays for all cross terms. For the second inequality root the incidence tree at the row vertex. A block with $z$ descendants contributes at most $D_{r,b}+zM_{r,b}\le D_{r,b}+zr$, against a path increment $C(r+z+1)-C(z+1)=C(r+1)+zr$. At a common vertex use $C(a+b+1)\ge C(a+1)+C(b+1)$. The bridge increments are exact in both arguments. For the last inequality bound any route by the sum of all block diameters. In each case divide the losses by the corresponding cycle ranks and take the minimum.

If $\lambda=0$, use the path bounds. One may also return these in any state where precision is unnecessary. If $\lambda>C(u-1)$ the graph has a single block, since a partition of $u$ into at least two positive integers gives a sum of their $C$ values of at most $C(u-1)$.

Conversely, in a 2-connected block of order $p=h+1$ choose a vertex $v$ of minimum degree $d_0$. Its possible degrees are in
$$
\max(2,h-A)\le d_0\le\left\lfloor\frac{2(h+\ell)}p\right\rfloor .
$$
Removing $v$ leaves a connected graph $J$ of order $h$ and cycle rank $\ell-d_0+1$, with $A-(h-d_0)$ missing edges. The complements of the original block and of $J$ both have maximum degree at most $h-d_0$. Let $K',D',M'$ bound the corresponding quantities on $J$ using the minimum of (12) and (13) when applicable.

To send a unit current from $v$ to $y\in J$, split it equally over the $d_0$ incident edges. In $J$ use the average of the minimum-energy flows from the neighbors $a$ to $y$. The squared norm identity for a mean of vectors and the minimum-energy principle give
$$
R_B(v,y)\le\frac1{d_0}+\frac1{d_0}\sum_{a\sim v}R_J(a,y)
-\frac1{d_0^2}\sum_{\{a,b\}\subseteq N_B(v)}R_J(a,b).
$$
The difference of two electrical flows with a common sink is the electrical flow between their sources. Its squared norm is the corresponding resistance. Comparison with $K_h$ gives $R_J(a,b)\ge2/h$. Restoring $v$ cannot increase resistances between old vertices. Therefore we can use
$$
\begin{aligned}
M &\le M'+1/d_0-(d_0-1)/(d_0h),\\
D_v&:=\sum_{y\in J}R_B(v,y)\le\min\{hM,\ D'+(p-d_0)/d_0\},\\
K &\le K'+D_v,\qquad D\le\max\{D_v,D'+M\}.
\end{aligned}
$$
At each step intersect these estimates with all earlier ones, and finally take the coordinatewise maximum over possible degrees. A call from a block to a general connected graph decreases the order strictly. A call in the opposite direction does not increase it. The procedure terminates.


## 6  Small blocks and small orders

Let $Z_*(n)$ be the largest value in (3) over $3\le p\le n$ with $p(C(p)-n+p+1)\ge2(n-p)$. This is attained by an actual graph. We need to classify all graphs with $HT(G)\ge Z_*(n)$. The rule (1) is not used in these comparisons.

### 6.1  Blocks with $2\le h<144$ and $n\ge11$

Let $N_0=\max(144,3h)$.

**Long exteriors.** In fact, for every $h\ge2$ and $t\ge2h$ we have $4B_0\ge3N\ell$. Put $\Delta(t)=24B_0-18(h+t)\ell$. Its slope is $3h^2+21h-24D+18A$. For $h\le5$, use $6D\le h(h+2)$ to bound the slope below by $h(13-h)$. For $h\ge5$, (11) gives $2D\le3h+A$, and the slope is at least $3h(h-5)$.

It suffices to check $t=2h$. For $h\le4$ the cycle bounds give $\Delta(2h)\ge h(-9h^2+41h+4)+54hA\ge0$. For $h\ge4$ use $4K\le4h+A(h+1)$ to get
$$
\Delta(2h)\ge h(h^2-9h-16)+6A(4h-1)+24h(3h+A-2D).
$$
For $A\le2$ the diameter bound following (12) gives $D\le h$, so the right side is at least $h(h^2+15h-16)$. For $A\ge2$ the last term is nonnegative and the first two sum to at least $(h-4)(h^2-5h+12)+36>0$.

In particular, for $N\ge N_0$ use $2NB_0\ge T_h-d$ in (9) to obtain
$$
V_{h,\ell}(L)\le 2NS_N+2LS_N-\tfrac32 NL^2
\le 2NS_N+\frac{2S_N^2}{3N}<Z_*(n).
$$
Section 7.1 verifies the final strict inequality.

**The finite range.** For $\max(10,h)\le N<N_0$, we cover $1\le\ell\le C(h)$. For an interval $[A_1,A_2]$ of missing-edge counts put $\ell_0=C(h)-A_1$. Use the bounds at $A_2$ from basic and take $\delta=\max(2,h-A_2)$ in (5). These common estimates still satisfy $2NB_0\ge T_h-d$. For $L\ge\ell_0$, replacing the denominator in (9) by $\ell_0$ only increases the upper bound. For $L<\ell_0$, first replace $L/\ell$ by 1, then increase $L$ to $\ell_0$. Both operations can only increase the bound, since $S_N\ge B_0$. Thus it suffices to maximize a single concave quadratic over the integer interval
$$
\ell_0\le L\le \ell_0+C(t).
$$
For numerator $c_0+c_1 L-2bL^2$, with $b>0$, use the integer nearest $c_1/(4b)$ projected onto this interval. If the resulting bound is strictly below $Z_*(n)$ the interval is settled. Otherwise bisect. For a singleton with $A>0$ use the deletion recursion and the stronger deduction (6).

Test $A=0$ separately. If a clique block survives, check strict inequality again with $L\ge\ell+1$. For the cases left at $L=\ell$, verify the following three conditions for Section 8.
$$
2t\le n,\qquad p(C(p)-t+1)\ge2t,\qquad
2mh>3(h+4+4t/p). \tag{C}
$$

The run of proof/finite.py covers 23,797 pairs $(N,h)$ and 105,657,930 triples $(N,h,\ell)$. It also checks the long exterior estimate on 629 intervals. In the finite range 186,163 nonclique intervals are ruled out by the basic estimates, 435,505 singletons use the recursion, and 265 pairs $(N,h)$ go to the clique argument. All strict comparisons required above pass.

### 6.2  Orders six through ten

The proof at these orders uses no external graph database. In proof/small.py run over $L=0,\dots,C(N)$. First discard cases where the path bound of Section 2 is strictly below $Z_*(n)$. When $L=0$ or $4m<3c_n$, take a representative of every tree and add $L$ distinct nonedges in all possible ways. Every connected graph has a spanning tree. To generate the tree representatives, attach a new leaf at every vertex of a representative of the preceding order. Deduplicate by the minimum rooted code over all roots, where a rooted code is the sorted tuple of codes of the child trees.

All other cases satisfy (4). Test every feasible $h,\ell,L$ by (9), using (6) for noncliques. Each surviving block has $L=\ell$, so only trees remain outside. Every surviving clique passes (C). For the noncliques remove $A$ edges from $K_p$ in every way up to vertex permutations. Extend each core one leaf at a time, trying every attachment vertex until the order is $n$. Removing leaves in reverse order proves coverage.

| $n$ | Low ranks $L$ | Nonclique cores $(p,A)$ | Remaining cliques $p$ | Instances |
|---:|:---|:---|:---|---:|
| 6 | 0, 1, 2 | none | 4 | 336 |
| 7 | 0, 1 | (4,1), (5,2) | 4 | 356 |
| 8 | 0, 1 | (5,1), (5,2) | 4, 5 | 1,136 |
| 9 | 1 | (5,1), (5,2), (6,3) | 5 | 8,036 |
| 10 | 1, 2 | (6,1), (6,3) | 5, 6 | 88,740 |

The instance counts include duplicates. For these graphs first use $HT\le2m(N+W-m)-W$ from Foster's identity on edges, the distance bound on nonedge resistances, and the fact that each directed hitting time is at least the distance. For all remaining instances solve the first-step equations separately for each target and substitute back into every equation. Every enumerated instance is strictly below the target.


## 7  Large blocks

All terminating decimals below denote exact rationals.

### 7.1  Two preliminary estimates

For $n\ge145$ take $p$ nearest to $14n/25$. Then $p>n/2$ and the orientation condition in (3) holds. We use
$$
Z_*(n)\ge 2(C(p)+t)S_t-Q_t>F(n):=\frac{67}{3125}n^5+\frac{n^4}{50} .\tag{14}
$$
Here is an elementary check. Put $y=p/n$, so $0.555\le y\le0.565$. With the two explicit polynomials $f,b$ from the corollary of Section 9, expansion gives
$$
\begin{aligned}
2(C(p)+t)S_t-Q_t
&=f(y)n^5+b(y)n^4+\frac{1-7y^2+6y^3}{6}n^3\\
&\quad+\frac{-1+4y-3y^2}{6}n^2+\frac{y-1}{6}n .
\end{aligned}
$$
On this interval $f$ increases then decreases, and both endpoints give values above $67/3125$. Since $b'(y)=4y^2(1-y)-1/2>0$, we have $b(y)\ge b(0.555)>0.022$. The remaining three coefficients exceed $-0.04,0,-1/6$ respectively. Now $0.022-0.04/145-1/(6\cdot145^3)>0.02$, proving (14).

For $N\ge144$ we also have $F(N+1)>2NS_N+2S_N^2/(3N)$. Put $r=1/N,\ s=(1+r)(1+2r)/6$. After division by $N^5$ the right side is the convex function $2rs+2s^2/3$. The left side is at least $67(1+5r)/3125+r/50$, a straight line strictly higher at both endpoints $r=0,1/144$. Section 7.4 supplies polynomial certificates as well. Clearly $F(n)>n^3(n+1)/2$ in the stated range, as used in Section 3.

### 7.2  Resistance diameter for large blocks

**Lemma 4.** If $h\ge144$, then
$$
A\ge3\quad\Longrightarrow\quad M_B\le3A/(4h). \tag{15}
$$
For $A\le2$ we have $M_B\le2/(h-A)\le2.1/h$.

**Proof.** For $A\ge6h$ use (11). For $3\le A\le h-3$ use $2/(h-A)$ from Section 5.2 and $3A(h-A)\ge9(h-3)\ge8h$.

Suppose $h-3\le A\le6h$. Repeatedly delete a vertex of current degree less than $h/6$ until none remains. Write $s$ for the number deleted. The first $j$ deletions account for at least $5hj/6-C(j)$ different missing edges, counting each at its first deleted endpoint. For $j=9$ this exceeds $6h$. Hence $s\le8$. The remaining induced graph $J$ has order $q=p-s$ and complement maximum degree at most $k=5h/6-s$.

The largest eigenvalue of the complement Laplacian is at most $k+2A/k$. Omit isolated complement vertices and use the positive degrees as weights in the absolute row-sum bound. A row of degree $d$ gives at most $d+\min(k,2A/d)$. For $d\le2A/k$ the claim follows directly. Otherwise use convexity of $d+2A/d$ on $[2A/k,k]$. An edgeless complement is immediate. The least Laplacian eigenvalue of $J$ on the zero-sum subspace is therefore at least
$$
q-k-2A/k\ge 1+h/6-\frac{12h}{5h/6-8}>9.
$$
It follows that $J$ is connected and its internal resistance diameter is at most $2/9$.

Take two internally disjoint paths between the terminals and send half the current on each. On a path meeting $J$, replace the segment from its first to its last vertex in $J$ by a minimum-energy flow in $J$. If those vertices agree use the zero flow. By convexity the two internal flows, averaged, cost at most $2/9$ in energy. If both terminals are in $J$, just use $J$. For two outside terminals, at most $(s-2)+4=s+2$ edges remain outside or cross the boundary. For one outside terminal at most $(s-1)+2=s+1$ such edges remain. The two original paths are edge-disjoint, so these edges cost $1/4$ each.

If $s\le1$, the resulting bound is at most $2/9+1/2\le3(h-3)/(4h)$. For $2\le s\le8$,
$$
M_B\le 2/9+(s+2)/4\le\frac3{4h}(5hs/6-C(s))\le3A/(4h).
$$
The middle inequality already holds at $s=2,h=144$ and its slack increases in both variables over the range in use. $\square$

### 7.3  The scaled comparison

For $h\ge144$ write
$$
\begin{gathered}
x=h/N,\qquad w=1/h,\qquad r=xw,\qquad v=2A/h^2,\\
c=1-w-v=2\ell/h^2,\qquad s=S_N/N^3=(1+r)(1+2r)/6 .
\end{gathered}
$$
For an upper bound $\mu$ on $M_B/h$ use (15) or (11), respectively,
$$
\mu=3v/8+2.1w^2\quad(v\le1/10),\qquad
\mu=v/4+3w/2\quad(v\ge1/10).
$$
From $K_B\le h+A M_B$ and $D_B\le hM_B$, intersected with the cycle bounds as in (7),
$$
B_0\ge N^3x^2\beta,\qquad
\beta=\frac{(1+w)(3-2x+2r)}6-xw^2-(1-x+xv/2)\mu.
$$
Define
$$
U=s-2x^2\beta,\quad
G=\frac{67}{3125}(1+r)^5+\frac{r(1+r)^4}{50}-(2r+x^2c)(s-x^2\beta).
$$
Drop $T_t$ and $d$ in (10) and use the lower bound on $B_0$. Then
$$
\frac{F(n)-V_{h,\ell}(L)}{N^5}\ge G-\frac{c}{4\beta}(U_+)^2 . \tag{16}
$$
Actual parameters have $c>0$. The region requiring direct comparison is the box
$$
13/25\le x\le3/5,\qquad 0\le v\le3/50,\qquad 0\le w\le1/144 .
$$

- Outside this box certify $\beta>0$, $G>0$ and either $-U>0$ or $4\beta G-cU^2>0$. Thus (16) is strictly positive.
- Inside certify $\beta>0$ and $U<-7/2000$. The second line of (10) then shows that the bound at $L=\ell+u$ lies at least $7uN^3/1000$ below the bound at $\ell$. In this case retain $T_t$ and $d$ in the first line of (10).

### 7.4  Exact certificates

The polynomials are specified in proof/large.py. The checker proof/bernstein.py maps each interval affinely to $[0,1]$ and in each variable uses
$$
y^j=\sum_{i=j}^D\frac{\binom ij}{\binom Dj}\binom Di\,y^i(1-y)^{D-i}.
$$
The Bernstein basis functions are nonnegative and sum to one, so strictly positive coefficients certify strict positivity throughout the closed box. When this test is inconclusive, bisect one coordinate and compute the two arrays of coefficients by the de Casteljau recurrence. All arrays have integer entries with a common positive scaling factor. For a disjunction it suffices to certify one alternative on each subbox. Failure to certify within the depth limit raises an error.

All boundaries are included. The first two tests are those in Section 7.1. For the others use $w\in[0,1/144]$ and the indicated choice of $\mu$.

| Test | $x$ interval | $v$ interval | Leaves |
|:---|:---|:---|---:|
| Equation (14) | n/a | n/a | 1 |
| Long exterior | n/a | n/a | 1 |
| Left, small deficit | $[0,13/25]$ | $[0,1/10]$ | 12 |
| Left, large deficit | $[0,13/25]$ | $[1/10,1]$ | 1 |
| Right, small deficit | $[3/5,1]$ | $[0,1/10]$ | 1 |
| Right, large deficit | $[3/5,1]$ | $[1/10,1]$ | 8 |
| Middle, small deficit | $[13/25,3/5]$ | $[3/50,1/10]$ | 4 |
| Middle, large deficit | $[13/25,3/5]$ | $[1/10,1]$ | 8 |
| Direct comparison | $[13/25,3/5]$ | $[0,3/50]$ | 1 |

**An endpoint-only check.** An alternative is implemented in supplement/intervals.py. Write $x_-,x_+$ for the two endpoints and use the same convention for other coordinates. Both bounds on $M_B/h$ from Section 7.3 are valid at all feasible parameters, so let $\mu_+$ be the smaller of their values at the upper endpoints. On the full box we have
$$
\frac{B_0}{Nh^2}\ge
\frac{3-2x_+}6+\frac{w_-}2-\frac{2x_+w_+^2}3
 -(1-x_-+x_-v_+/2)\mu_+ .
$$
Use the right side as a lower bound, choose the unfavorable endpoints for the other positive factors, and test the strict comparison in (10) or the slope in the near region. Bisect one coordinate if inconclusive. This gives 12,444 closed boxes using only rational arithmetic.

### 7.5  Direct comparison

Now $2h/3\le t\le12h/13$, so $T_t=Q_t$ and the lollipop with this clique size satisfies (3). Write
$$
m_0=C(p)+t,\qquad E_0=hC(p)+th^2.
$$
Since $h\ge144$, we have $m_0/h\le t$, $E_0>2m_0 h$ and $2S_t>3m_0t/2$. For the first two use $t(h-2)>C(p)$. For the last use $(t+1)(3h+2+t)>9m_0/2$. Both follow by substituting $t\ge2h/3$ on the left and $t\le h$ on the right.

**At least three missing edges.** We have $N+\ell=m_0-A$. By (15) and (10),
$$
Z(n,p)-V_{h,\ell}(\ell)\ge
  2AS_t+E_0-2(m_0-A)\left[h+(A+th)\frac{3A}{4h}\right]>0 .
$$
The strict inequality uses $(m_0-A)(t+A/h)\le m_0t$ and the three preceding estimates.

**One or two missing edges.** Take $K\le h+2A/(h-A)$, $D\le2h/(h-A)$ and $d=(h-A)(C(p)+th)$. Since $2(t+1)\le3(h-A)$, we have $K+tD\le h+2t+3A$. The excess over $E_0$ is bounded by
$$
\begin{aligned}
2(m_0-A)(K+tD)-d-E_0
&\le 2m_0(h+2t+3A)-d-E_0\\
&=4ht+4t^2+A(6m_0+C(p)+th)<13Ah^2 .
\end{aligned}
$$
Use $t\le h$, $A\ge1$ and $6m_0+C(p)+th\le(9h^2+19h)/2<5h^2$. On the other hand $2AS_t=At(t+1)(3h+2+t)/3\ge At^2h\ge4Ah^3/9>13Ah^2$. Thus the lollipop of the same core size wins strictly.

**No missing edges.** With $K=h,\ D=2h/p$ and $d$ from (5), the corresponding excess is at most
$$
2th+4t^2h/p\le2t(N+t)\le3N^2/2 .
$$
Since $N\ge240$, an increase of at least one in rank beyond $\ell$ decreases the bound by at least $7N^3/1000>3N^2/2$ by Section 7.3. This leaves only $L=\ell$. The three inequalities (C) follow directly from $2h/3\le t\le12h/13$ and $h\ge144$.


## 8  Equality forces a single path

By Sections 6 and 7, any graph reaching $Z_*(n)$ has a complete block $K_p$ accounting for all its cycle rank. Equations (4) and (C) hold. There are only bridges outside the clique. Let $z_i$ be the number of exterior vertices attached at clique vertex $i$ and put $X=\sum_{i<j}z_i z_j$, so $\sum_i z_i=t$.

**Both endpoints in the clique.** The unit current from $i$ to $j$ gives potentials $2/p$ at $i$, zero at $j$ and $1/p$ at the remaining clique vertices. Every attached tree has the potential of its root. In the full graph this gives
$$
H(i,j)=h+\frac{2}{p}(t+z_i-z_j),\qquad i\ne j.
$$
Thus the internal pairs contribute
$$
hC(p)+\frac{2}{p}\left(tC(p)+\sum_{i<j}|z_i-z_j|\right)
\le hC(p)+\frac{th(p+2)}p,
$$
since $\sum_{i<j}|z_i-z_j|\le ht$.

**Exactly one endpoint outside.** The route from a clique vertex to an exterior vertex includes a bridge. For any such bridge with $i\le t$ vertices beyond it, the outward cost exceeds the inward cost by $2(m-2i+1)\ge2(C(p)-t+1)\ge4t/p$. The opposing difference inside the clique is at most $4t/p$. Hence the outward direction realizes the maximum for each such pair. The part of their total spent on clique segments is exactly
$$
\sum_j z_j\sum_{i\ne j}H(i,j)=th^2+4X .
$$

**Both endpoints outside.** Only pairs with different attachment vertices use a clique segment. Their combined contribution on those segments is at most $(h+4t/p)X$.

**All bridge contributions.** Root at the clique and merge branches in each attached tree as in Lemma 2. The bridge total is at most
$$
\sum_i P_{z_i}\le P_t-\frac{2m}{3}h X .
$$
If some vertex, including an attachment vertex, has two nonempty child branches, (4) is strict in the comparison of their combined budget with the sum of their individual budgets, since their total size is at most $t<N$. In this case the bridge total is strictly below $\sum_i P_{z_i}$. By (C), $P_t=2mS_t-Q_t$.

Adding the four contributions and using (3) now gives
$$
HT(G)\le Z(n,p)-\left(2mh/3-h-4-4t/p\right)X.
$$
The coefficient of $X$ in parentheses is positive by (C). Reaching the target requires $X=0$ and no branching. All exterior vertices therefore lie on one path from a single attachment vertex, or there are no exterior vertices. Both cases give $L(n,p)$.

## 9  Choosing the clique size

For $6\le n\le10$ the comparisons in Section 6.2 and (3) give the unique optimal sizes $4,4,5,5,6$, in agreement with (1). Let $n\ge11$. By (C) only $\lceil n/2\rceil\le p\le n$ need be considered. Every size in this interval satisfies the orientation condition of (3).

Using $t=n-p$ and
$$
Q_t=(2n+1)t(t+1)(2t+1)/6-2C(t+1)^2-n C(t+1),
$$
take the difference in (3). For $p<n$ it simplifies to
$$
Z(n,p+1)-Z(n,p)=g(n,p)/6+\frac{2n}{p(p+1)}. \tag{17}
$$
Since $Z(n,p)+2n/p$ is an integer, $g(n,p)/6$ is an integer as well. The last fraction in (17) lies strictly between 0 and 1. Thus neighbors never tie, and increasing $p$ by one improves the score precisely when $g(n,p)\ge0$.

The positive root in $p$ of $r(n,p)=n^2+np-5p^2$ is $an$. Substitute $n=p+t$ to obtain
$$
g(n,p)=2pt\,r(n,p)-2t^2(3p+t)+3p^2+10pt-9p+2t-12 .
$$
Here $p\ge6$ and $1\le t\le p$.

- If $p+1\le an$, then $r(n,p)=r(n,p+1)+9p+5-t\ge8p+5$. The first term is at least $16p^2t$, the second at least $-8p^2t$, and the remaining terms have positive sum.
- If $p\ge an$ then $r(n,p)\le0$. For $p\le2t$ we have $t\ge3$ and $3p^2+10pt\le16pt<6pt^2$. For $p>2t$ use $r(n,p)=t^2+3pt-3p^2\le-p^2$, so $3p^2+10pt\le8p^2<2p^3t$. Both cases give $g(n,p)<0$.

Since $a$ is irrational and $k=\lfloor an\rfloor\ge\lceil n/2\rceil$, all steps with $p<k$ have positive difference and all steps with $p>k$ have negative difference. The sign rule for the single remaining step at $p=k$ gives (1) and proves uniqueness. $\square$

### Corollary. The first two terms of the global maximum

Write $Z_{\max}(n)$ for the largest index among connected simple graphs of order $n$. The theorem implies
$$
Z_{\max}(n)=\frac{102+7\sqrt{21}}{6250}\,n^5+
 \frac{363-67\sqrt{21}}{2500}\,n^4+O(n^3).
$$
Indeed put $y=p/n$. Expansion of (3) for $1/2\le y\le1$ gives coefficients of $n^5$ and $n^4$ equal to
$$
f(y)=\frac{y^2-3y^4+2y^5}{6},\qquad
b(y)=\frac{1-3y+8y^3-6y^4}{6},
$$
respectively, with a uniform $O(n^3)$ remainder. By (1), $p_*/n=a+O(1/n)$. Since $f'(a)=0$, replacing this ratio by $a$ in the two coefficients costs only $O(n^3)$ in total. Substitution gives the stated constants. Rounding the clique size can affect the expansion only at order three or lower.

## 10  Reproducibility and scope

The three primary programs use only the Python standard library. They handle exceptional small orders in proof/small.py, the finite comparisons in proof/finite.py and the closed-box tests in proof/large.py. See README.md for commands and the verification records. Three further calculations check different parts of the proof.

- scripts/check_finite.c visits all finite triples individually. It rounds upper estimates up and deductions down, locating the maximum by binary search on first differences. It separately checks 487,344 long-exterior cases. It leaves the same number of clique cases as the rational program.
- scripts/check_boxes.py reconstructs the inequalities from the unscaled variables on a different, fixed subdivision. Substitute $y=(a+bz)/(1+z)$ on each interval $[a,b]$, multiply by $(1+z)^D$, and interpolate the monomial coefficients from $z=1,\ldots,D+1$. Strict positivity of all coefficients covers both endpoints. This check uses 27 boxes in total.
- scripts/check_optimizer.py computes both directions of each pair for all lollipops with $6\le n\le120$ and compares the optimizer and first differences through order 3,000.

### Exhaustive graph counts

An independent enumeration with [geng from nauty](https://pallini.di.uniroma1.it/) covered all connected simple graphs up to isomorphism for orders six through eleven. The counts agree with [OEIS A001349](https://oeis.org/A001349). The program scripts/check_census.py derives the entire edge-count histogram from Burnside's lemma and compares it with the raw output.

The first pass uses the distance bound in Section 6.2, then lowers the resistance bound from two to one for nonadjacent vertices with at least two common neighbors. Only strict losses are discarded. For the remaining graphs the first-step equations are solved and checked by substitution. At order eleven the two bounds discard 1,005,506,398 and 1,142,811 graphs respectively, leaving 51,356 for exact evaluation.

A second pass at orders six through ten uses no pruning. It inverts $\mathcal L+\mathbf1\mathbf1^T$, checks the matrix product, recovers the directed hitting times and checks the defining equations. This covers 11,989,733 graphs, 1,073,950,888 directed equations and two resistance profiles on each of 12,100,897 nonbridge blocks. It also checks segment counts, local deductions and (8) whenever the edge condition for (4) holds. The second pass gives the runner-up scores below. Each maximum is attained by exactly one isomorphism class.

| $n$ | Connected graphs | Optimal $p$ | Maximum $HT$ | Runner-up |
|---:|---:|---:|---:|---:|
| 6 | 112 | 4 | $224$ | $223$ |
| 7 | 853 | 4 | $933/2$ | $432$ |
| 8 | 11,117 | 5 | $4354/5$ | $842$ |
| 9 | 261,080 | 5 | $7632/5$ | $1470$ |
| 10 | 11,716,571 | 6 | $7595/3$ | $2443$ |
| 11 | 1,006,700,565 | 6 | $11950/3$ | Not computed |

### Scope of formal checking

The following files in the lean directory use Lean 4.36.0 and its core library. Each file is checked by the kernel.

- Network.lean derives the maximum principle, commute identity and (2) from weak formulations of the current and hitting-time equations. Local.lean checks the merging estimate of Section 3 and proves the constant, linear and quadratic counts for (5) on arbitrary finite lists.
- Blocks.lean proves (8), the single-block selection, the quadratic estimates and the grouping inequalities for arbitrary decorated trees of integral branch sizes under the local hypotheses. Reduction.lean proves Cauchy-Schwarz, monotone substitution in (6), the half-budget bound (7), the long-exterior upper estimate and the change of scale.
- Flow.lean proves the variance identity for finite lists of currents, its consequences for the diameter and row sum after deletion, and convexity for merging two half-flows. Diameter.lean checks the scalar consequences of the chord count, complement spectral estimate and deletion argument.
- Exterior.lean proves the long-exterior estimate, the rounding bound (14) and the comparison with the small-block envelope. Domain.lean certifies the polynomial signs and coverage in Section 7.3 for rational parameters. The kernel rechecks the identities and positivity in the certificates generated by scripts/build_domain.py.
- Comparison.lean proves the normalized quadratic comparison and the three strict estimates in Section 7.5. Clique.lean proves the three clique-segment counts for arbitrary attachment lists and the necessity of at most one occupied root and a tight bridge bound. Optimizer.lean proves uniqueness for (3) on $n/2\le p\le n$ for all $n\ge11$ and checks the five smaller outputs.

This working paper remains subject to independent mathematical review. Full formalization would also require the general graph-to-tree reduction, the spectral estimates and flow constructions, the correspondence between the programs and the stated finite inequalities, and the interpretation of the equality conditions on the original graph.

## Appendix A. A computation-free proof at large orders

For $n\ge10\,001$ the main theorem can also be proved entirely by hand. We use the basic estimates of Sections 2 through 5.1, the simple diameter bound of Section 5.2, the analytic lemma for $t\ge2h$ in Section 6.1, the comparisons of Sections 7.2 and 7.5, and Sections 8 and 9. All decimal numbers below are exact rationals.

### A.1  Lower bound and normalization

Put $r=1/N\le0.0001$ and $s=S_N/N^3=(1+r)(1+2r)/6$. Recall the function in the corollary of Section 9,
$$
f(y)=y^2(1-y)^2(1+2y)/6,\qquad
f'(y)=y(1-y)(1+y-5y^2)/3 .
$$
It increases and then decreases on $[0,1]$, peaking at $a=(1+\sqrt{21})/10$. Since $\sqrt{21}<4.583$,
$$
f(a)=(102+7\sqrt{21})/6250<0.021453 .
$$

Take $p=\lfloor 0.56 n\rfloor$ and $t=n-p$. We have $a<p/n\le0.56$ and the orientation condition in (3) holds. Since $Q_t\le2tS_t$ and $S_t\ge t^2(3n-2t)/6$,
$$
\frac{Z_*(n)}{N^5}\ge (1-2/n)(1+1/N)^5 f(p/n)
 \ge f(0.56)=\frac{628474}{29296875}>0.02145 .
$$
Here $(1-2/n)(1+1/N)^5=(1-r)(1+r)^4\ge1$.

Suppose $HT(G)\ge Z_*(n)$ and put $\eta=HT(G)/N^5$. This lower bound rules out the case $m\le3n^2/(2N)$ in Section 3, since $n^3(n+1)/(2N^5)<0.001$. Thus (4) holds and $L>0$. Use the actual $K_B,D_B,M_B$ and the basic deduction $d$ in (5). Choose a block by (9). All subsequent local parameters refer to it. Using $T_N\ge0$ and $T_h-d\le2NB_0$ gives
$$
HT(G)\le 2(N+L)S_N-2L^2 B_0/\ell .
$$
If $t\ge2h$, the estimate $4B_0\ge3N\ell$ of Section 6.1 implies $\eta\le2rs+2s^2/3<0.02145$, a contradiction. Hence $x=h/N>1/3$.

### A.2  Factoring the loss in terms of the cycle ranks

Define
$$
\theta=\frac{\sqrt{2L}}N,\quad b=\frac{\sqrt{2\ell}}h,\quad
c=b^2,\quad w=1/h,\quad v=2A/h^2=1-c-w,\quad
\mathcal B=\frac{B_0}{Nh^2}.
$$
Then $0<xb\le\theta\le1$, $w=r/x<3r$, and our upper estimate reads
$$
\eta\le(2r+\theta^2)s-\theta^4 \mathcal B/c. \tag{A1}
$$

Use just the first inequality of (11), namely $M_B/h\le v/4+3w/2$, together with $K_B\le h+AM_B$ and $D_B\le hM_B$. The key is the following factorization.
$$
\begin{aligned}
\mathcal B &\ge \frac{(1+w)(3-2x+2r)}6-xw^2
       -(1-x+xv/2)(v/4+3w/2)\\
  &= c\,\frac{3-2xb}{6}+\Delta,\\
\Delta &=\frac{(1-x)(1-c-3w)}4
  +\frac{x(1-b)^3(1+3b)}{24}
  +\frac{rc}{2}-\frac{rw}{24}.
\end{aligned}\tag{A2}
$$
In (A2), when $w$ tends to zero the two leading terms of $\Delta$ are nonnegative. The second is strictly positive at any limiting $b<1$, which explains the preference for a complete block.

For finite $N$ we first establish
$$
\mathcal B/c\ge(3-2xb)/6-0.6r .
$$
- For $c\le1/6$, (7) gives $\mathcal B\ge(3-2x)/12\ge1/12$, so $\mathcal B/c\ge1/2$.
- For $1/6<c\le0.95$, we have $1-c-3w>0$ and $c/2>w/24$, hence $\Delta\ge0$.
- For $c>0.95$, since $1-c\ge w$, the first term in $\Delta$ is at least $-(1-x)w/2\ge-r$. Thus $\Delta/c\ge r(1/2-(1+w/24)/0.95)>-0.6r$.

### A.3  Locating the witness block

Using $2s<0.334$ and $s-1/6<0.501r$, substitution into (A1) gives
$$
\begin{aligned}
\eta&\le f(\theta)+r e(\theta)-\theta^4(\theta-xb)/3,\\
e(y)&=0.334+0.501y^2+0.6y^4 .
\end{aligned}\tag{A3}
$$
The last term in the upper bound is nonpositive. First use $e(1)<1.44$, then $e(0.59)<0.59$. By monotonicity of $f$ on either side of $a$, the following endpoint comparisons first restrict $\theta$ to $(0.53,0.59)$, then to $(0.54,0.58)$.
$$
\begin{aligned}
\max\{f(0.53),f(0.59)\}+0.000144&<0.02145,\\
\max\{f(0.54),f(0.58)\}+0.000059&<0.02145 .
\end{aligned}
$$
Moreover (A3) gives $0\le\theta-xb<3(0.021453+0.000059-0.02145)/0.54^4<0.003$. In particular $x\ge xb>0.537$.

We claim that $c>0.94$. Otherwise $1-c-3w>0.0591$. For $x\le0.85$ the first term in $\Delta$ is at least $0.15\cdot0.0591/4$. For $x>0.85$ we have $b\le\theta/x<0.7$, so the second term is at least $0.85\cdot0.3^3/24$. In both cases $\Delta>0.0009$ even after subtracting $rw/24$. Substitute (A2) directly into (A1). Using $xb\le\theta$ and $c\le1$ yields
$$
\eta\le f(a)+0.0001\,e(0.59)-0.0009\cdot0.54^4<0.02145,
$$
a contradiction. It follows that $x\le\theta/\sqrt c<0.58/\sqrt{0.94}<0.60$ and $v<0.06$.

### A.4  From localization to exact optimality

We have $0.52<x<0.60$ and $h\ge144$. The first line of (A2) gives $\mathcal B\ge(3-2x)/6-0.008$, since $1-x+xv/2<0.498$, $v/4+3w/2<0.01545$ and $xw^2<10^{-7}$. As $x^2(3-2x)$ increases on $[0,1]$, we obtain
$$
\frac{S_N-2B_0}{N^3}=s-2x^2 \mathcal B
\le s-\frac{0.52^2(3-2\cdot0.52)}3+2\cdot0.6^2\cdot0.008<-7/2000 .
$$

This is exactly the slope required in (10) and Section 7.5. For $A>0$ the lollipop of the same core size wins strictly. For $A=0$ and $L>\ell$ the extra cycle rank also causes a strict loss. Therefore the block is complete and accounts for all cycle rank. Section 8 forces a single attached path and Section 9 gives the unique clique size. The theorem for $n\ge10\,001$ follows without computer-assisted case analysis. $\square$

The optional program supplement/check_identities.py checks the displayed polynomial identities and numerical comparisons by exact arithmetic.
