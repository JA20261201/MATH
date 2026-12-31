# Single deletion: independent exact reconstruction of the energy-three obstruction

Reconstructed after the workspace reset; not peer reviewed. Fresh execution of
audit.py provides the finite evidence below. No previous log or binary is a
premise. Let T=[c=a+b,d=a+2b mod 3] and delete the origin word, which is
equivalent to any other word by translation of the codeword plane.

Each balanced cut is Y=M+QP+Q²C, where P is the diagonal matrix with eight
ones and zero at label 0. If rank(Y)≤5, then rank(M)≥3: P+QC has an
8-minor that is nonzero modulo every prime dividing Q. Energy≤3 forces
M to have exactly three ±1 entries in distinct rows and columns. Move
those three pivots by integral unimodular operations to I3, and apply the
same operations to P,C. The trailing part of P is a signed partial
permutation supported on the surviving labels outside the union of the
three row labels and the three column labels. If at least three such
labels remain, select their three rows and columns and the constant
I3 block. Divide the three trailing rows of that 6-minor by Q. Modulo
Q the determinant is ±1, since the divided matrix is block lower
triangular with I3 and a signed permutation on the diagonal. This
contradicts rank(Y)≤5 at every integer Q≥2. Hence six of the eight
surviving labels must be covered, so all six row/column endpoints are
distinct and none is deleted.

Across all three cuts the independent 81-choose-3 scan yields
85,320→3,360→296→8 labelled supports. Instead restricting all cells
to nondeleted labels first yields 48 allowed cells and 17,296→1,248→
192→8 supports. The actual final triples agree.

For each support omit its unique constant slot. Let the remaining three
spaces have tensor product H of dimension 27. The three augmented
pair-image maps F0,F1,F2 into H give the linear map
K=(F0(v0)−F1(v1), F0(v0)−F2(v2)). A simple tensor gives three images
of dimensions three with a common product line, so K has rank≤8.
Consequently K has rank≤40 on CP rank≤5, also on complex border rank≤5
since minors are polynomial. The independent pencil layout reverses the
remaining axes and uses a different column ordering from the original
audit; pivots are selected in reverse order. On all 64 sign assignments,
A=K(R) reduces by integral unit operations to I24⊕0, transforming
L=K(T−e0) by the same changes of rows and columns. Its trailing block
has eighteen unit pivots. Apply the derivative pivot operations on the
trailing rows and columns only, keeping the leading constant block
unchanged. The 42-minor of K(X)=A+QL+Q²K(C) selected by these charts,
after division of the final eighteen rows by Q, is block lower
triangular modulo Q with I24 and I18 on the diagonal. Its determinant
is 1 mod Q, hence nonzero. This contradicts the necessary bound 40.

Thus no single-punctured target has complex border rank≤5 at E≤3
for **any integer Q≥2**. Ordinary and real lower bounds follow.
The omitted slot is support-dependent, not one fixed slot for all.
Combining with the independent uniform construction, the single-
deletion energy threshold for rank≤5 is four. The double-deletion
energy threshold similarly uses the earlier separate E≤3 rank-four
obstruction.

No claim here about Lean-formalized geometry or human peer review.
