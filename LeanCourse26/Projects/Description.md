## Project Description

Graph partition with degree constraints

We have proven three results about graph partitions with degree constraints, as stated in https://dgrozev.wordpress.com/2021/01/16/graph-partitions-under-degree-constraints/.

The first result named `exists_partition_maxDegree_le` in GraphPartitionProject.lean, states that for any undirected Graph $G$ with maximum Degree $\Delta$ and $d_1$, $d_2$ positive integers s.t. $d_1+d_2=\Delta -1$, the set of vertices $V$ can be partitioned into two subsets $V_1$, $V_2$ s.t. the induced subgraphs have maximum degrees at most $d_1$ and $d_2$ respectively.

The second result named `exists_partition_maxDegree_k` in GraphPartitionProject.lean is a generalisation of the first: For any undirected Graph $G$ with maximum degree $\Delta$ and nonnegative integers $d_1,d_2,\dots,d_k$ with $d_1+d_2+\dots+d_k\ge \Delta -k +1$, the set $V$ of the vertices of $G$ can be partitioned into sets $V_1,V_2,\dots,V_k$ so that the subgraph $G_i$ induced by $V_i$ has maximum degree at most $d_i\,,\, i=1,2,\dots,k$.

The third result named `exists_partition_with_vertex_degree_bounds`in GraphPartitionProject.lean is in turn a generalisation of the second: For any undirected Graph $G$ and functions $f_i : V(G)\to \mathbb{Z}_{\ge 1}, i=1,2,\dots,k$ $k\ge 2$, s.t.
  $d_G(v)<f_1(v)+f_2(v)+\dots+f_k(v), \forall v\in V(G)$
There is a partition $V_1,V_2,\dots,V_k$ of the set of vertices $V$ inducing subgraphs $G_i,i=1,2,\dots,k$ s.t.$d_{G_i}(v)<f_i(v) \forall i=1,2,\dots,k, v\in V_i$.

The proofs of the first and third result are given explicitly where as the second result is proven as a corollary from the third. Both proofs follow the same minimalisation argument. There is one proof of the third result using the first result and induction and one proving the statement without the first result.

There is also a different way to state the third result using graph colorings.
For any undirected Graph $G$ and functions $f_i : V(G)\to \mathbb{Z}_{\ge 1}, i=1,2,\dots,k$ $k\ge 2$, s.t.
  $d_G(v)<f_1(v)+f_2(v)+\dots+f_k(v), \forall v\in V(G)$
there is a coloring $c : V(G) \to \{\text{Colors 1 to }k\}$ of $G$ with $k$ colors, s.t. every vertex $v$ has a maximum of $f_{c(v)}(v)$ neighbors in the same color.

Prior to handing in your project, replace this text by a project description (or include a pdf file with a project description), answering the following:
* What are the main results in your formalization.
* Do you have any `sorry`'s or unfinished proofs? Describe what part (if any) is unfinished.
* What references/sources have you used?
* If you used AI: what tools did you use? How did you use it?
