# Fixed fourth-drop q34 reduction via simulation of q35 resources

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary-mathematics partial theorem, independent of new q34 checker. It relies on the completed exact q35 proof's necessary resources and coverage, not on simply applying its conclusion at another q.

Let d=4 and q=34. Integral A, C=4I+A, E=||A||²_F. Count h high Smith factors at modulus 2^(q+2), including zeros. Suppose E<16h; let s=dim ker C, a algebraic multiplicity −4, H=h−s>0, R=E−16s>0, g=(a−s)/R. If h≤a then Schur already contradicts E<16h, so take h>a. Suppose
R ≤ (32/33)·16 H.
For j=1,2 set q_j=34−2(j−1), q_j^+=q_j+1, i.e. 34→35 and 32→33. Since q_j/(q_j+1)≥32/33, q_j H/R≥q_j^+/16. Thus all four unfiltered/filtered target torsion transfers yield normalized lower at least q_j^+ ln2/16, exactly q35 requirement. In the norm-aware higher-power group theorem, actual L_j=q_j(h−a)=R q_j(H/R−g) satisfies
L_j ≥ R q_j^+(1/16−g)=:L_j^+,
because q_jH/R≥q_j^+/16 and g≥0. The actual ν₂ f(−4) and α₂=ν₂ f(0) obey L_j≤2J_j+ν₂ f(−4) and L_j≤2J_j+(q_j/2)α₂. Since α₂≥0 and q_j^+≥q_j, these imply L_j^+≤2J_j+ν₂f(−4), L_j^+≤2J_j+(q_j^+/2)α₂. These are precisely the input inequalities for the q35 normalized characteristic, rank-norm, exceptional orbit adjusted fourth trace, entropy and FM resources. Every other structural/energy/rank variable is independent of q. Consequently the final [exact q35 certificate](Rank-Entropy-FM-Q35.md) excludes the same normalized outer domain, contradiction. This establishes E≥16h under the above ratio hypothesis. It is not applying a monotonicity claim in the wrong direction: the q35 *resources* individually hold by stronger energy normalization at q34.

As R is integer and E<16h, H≤2 implies R≤16H−1≤16H·32/33 because 16H≤33. Thus all potential q34 counterexamples with H≤2 are excluded, regardless of dimension.

For k=4, suppose rank-drop lift achieved E<64, h≥4. Integer energy E≤63. If h≥5 then R≤63−16s≤16H−17 and s≤3, so ratio holds (16H may be arbitrarily large but using R fixed ≤63 and H≥5−s, ratio for smallest H suffices: 33R≤33(63−16s)≤512(5−s)=512H). If h=4 and s≥2 then H≤2. If h=4 and E≤62, then 33R≤33(62−16s)≤512(4−s) for all s≥0. Therefore only E=63,h=4,s∈{0,1} remains. If s=0 nonsingular C, Yeo's existing nonsingular all-k theorem applies (t=ceil(q/b)=17 and bt<b+q; the nonsingular cost is at least 4t=68). Even without relying on that result, s=0 means X=A integral and rank X≤number nonzero entries≤E=63, b1≤1. For s=1, R=47,H=3. Integer Gram two-log rank bound from previously independently audited [Nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md) (E−rank A>a(d²−1−b) for a algebraic multiplicity −d, hence with a≥s=1, E−rank A>13) yields rank A≤49. In orthonormal ker C splitting A=[−4I,U;0,X], rank A=s+rank X, so r1≤48 and b1≤48/47. Exact transfer req1=102 ln2/47, req2=96 ln2/47; trace X integer since tr A=−4s+tr X and r1,r2 integral. Residual possible cases h=4,s=1,a∈{1,2,3}, R=47 fixed. The remaining cases are excluded in the companion [fourth-drop certificate](Q34-Fourth-Drop-Saturation.md).

For a single conservative specialized checker combining s=0 and1, use b1≤48/47 and normalized transfer lower min(H/R)=4/63; if nonsingular case separately discharged, use stronger exact H/R=3/47. The old compact b1,b2,η,τ bounds need re-check under the altered req thresholds. Generic q34 group resources remain valid; actual H/R can strengthen their RHS further if desired.

Strictness detail in the cited two-log lemma: source §D displays a weak ≥. For a>0, the top a singular square logarithms have positive sum at least 2a ln d, so at least one x>1. At this root γ>0 and ln(x−1)<ln x, hence g(x)>φ(ln x) strictly. The other terms retain weak inequality, giving w>a(d²−1−b). This directly justifies integer w≥14 at a≥1.

## General resource simulation and unconditional interpolation

For every integer 4≤q≤35, put q_j=q−2(j−1) for j=1,2, and Q_j=35−2(j−1). Both q_j≥2=b, so the same truncated higher-power group theorem holds, including endpoint q_2=2. The proof above is unchanged if replace ratio hypothesis by R≤16H·(q−2)/33, since q_j/Q_j≥(q−2)/33 (for j=1 this is q/35≥(q−2)/33 iff q≤35, j=2 equality). Thus q_j H/R≥Q_j/16, and L_j=q_j(H−gR)≥Q_j R(1/16−g), as g≥0, q_j≤Q_j. The actual group inequalities imply their Q_j versions by nonnegative α₂. All q35 certificate resources and compact-domain bounds therefore hold, contradiction whenever E<16h. Cases H=0 or h≤a are immediate E≥16h by Schur and do not require normalization.

Consequently, for every 4≤q<35 and any h>0, either E≥16h or necessarily R>16H·(q−2)/33. In both cases E>16(q−2)h/33: in the second case E=16s+R>16s+16(q−2)(h−s)/33≥16(q−2)h/33, since q−2<33. For a drop k≥1, h≥k; integer energy then implies
F_k(q,2,n) ≥ floor[16(q−2)k/33]+1.
This assertion is independent of dimension (n≥k for attainable drops). q=35 is separate: the completed certificate gives E≥16h and diagonal deletion attains F_k=16k, not floor+1. Example coefficients q34 512/33, q33 496/33, q32 480/33. This is an unconditional interpolation bound, not saturation for all k at q<35; lower precision prior theorems may be stronger.

Additional k4 simplification: in the remaining E=63,h=4,s=1 case, a≥2 would imply strict Gram w>26, hence rank A≤36, r1≤35, b1≤35/47<4/5. The actual transfer req1=102 ln2/47 exceeds .8-rank tangent value .1+(4/5)(ln5−.1+ln(5/4)) (approximately 1.5043 versus1.4861; exact interval precheck in specialized source). For all b1≤.8 the tangent upper is increasing in b1, so b1<.8 impossible. Thus a=s=1 and g=0.
