# Exact interval-box relaxed witness and targeted coupled entropy upper

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

No integer matrix counterexample and no feasible exact outer point found.

## 1. Diagnostic witness and exact reconstruction
At center coordinates (b1,b2,eta,tau)=(1.009891,.9502536,.0501425,.0915897), take each coordinate interval ±.0005, then existing clamp. Affine-g source test returns −1 (not pruned). Exact center point test returns8 (FM excludes). A feasible point of the **weakened interval LP**, not of the true nonlinear necessary constraints at center, is below, rational fractions verified by exact arithmetic against all FM L inequalities, all spectral upper/lower inequalities and entropy envelope lines, and j lower:
```json
{"t":-1,"rec":{"v":["14305221864277247418337","20067411780086000000000"],"g":["2022248411082472779","191268199247528000000000"],"x":["499204787533830981050093714318206715609104311677","2133591507178695891099083947922000000000000000000"],"j":["1032444958323746191730670853283","1254213236255375000000000000000"],"dec":[0.7128583407289778,0.000010572841795124544,0.23397392886792215,0.8231813606163587],"vBounds":[0.7125560224579555,0.713160659],"gBounds":[0,0.00002114568359024909],"xBounds":[0.23374655666069452,0.23420130107514975],"line":["1721476144","-403987267"]},"centerResult":8}
```
Reconstruction at surviving Fourier–Motzkin segment: choose v midpoint between exact rational lower/upper bounds ln/ld and hn/hd; solve all L rows a*g+b*v<=c for rational g lower/upper, choose midpoint. For upper/lower spectral rows solve g,x,v with fixed g,v for x bounds, choose midpoint. j0=aa*v/S+bb/S from active envelope line. Check every inequality exactly by cross multiplication. Center with same v has active envelope jmax .816968182668 versus box witness .823181360616 (difference .00621), direct log j lower .812592476. Largest normalized center violations are pair rows86/87 = total energy upper combined with q1/q2 characteristic lower; v+x≈.9468 but center jmax requires greater x, over A0≈.9498575. Binding envelope line index118 of 140 is ldEntropyExtra j1 third tangent, mu=.5, nil energy anchor=.5. The source below targets that line. No actual point feasibility or integer witness asserted.

## 2. Exact correlated entropy offset
Previous ldEntropyExtra line derives for fixed j,u,mu,D:
 den*j0 <= [2δraw−Qconst/P + b_j C0+j b_j ln u] + [b_j a/(A0 u D)]v + ell*den (j2 only),
where den=mu−ldK(qj)/P>0, C0=lnD−1+1/D, Qconst=b_j−θ+ldConst, θ≤u+(1−u)η, A0=1−η. Here power baseline raw U_j, δraw=raw−req; on actual admissible matrix raw>=req (transfer necessary). Existing clamp max(0,upper δ) safe but unnecessary for tighter actual stack formula. Offset numerator base expands exactly
 2 rawU_j+b_j(C0−1/P+j ln u)+(u+(1−u)η)/P−ldConst/P−2req.
Evaluate as 2 fUTanAff(j,b_j,e,t; bs=(C0−1/P+j ln u)/2, es=(1−u)/(2P), cs=(u−ldConst)/(2P)−req). Divide by fixed outward positive den and retain min with previous offset (same slope) to avoid dependency. This is valid for either exact log-scalar parameter set, provided fUTanAff shifts P,ldConst consistently. No new energy or lattice subtraction. First offset-only prototype reduced witness offset but box still survived, and no local visit reduction observed.

## 3. Additional coupling using proven positive lower v
Before ldEntropyExtra adds its lines, get jl=ldLower(...), rigorous actual j0 lower. All existing entropy lines j0<=aa*v+bb with aa>0 yield v>= (jl−bb)/aa. Clip max with zero; if lower exceeds A0 upper, box impossible already, capping at A0 upper is conservative. Let vmin this fixed rational lower. For new line true slope s(b,e)=b_j a/(A0 u D den) and outward upper bar_s (previous slope), since v>=vmin and bar_s>=s,
 s v <= bar_s v + (s−bar_s)vmin.
Now bound offset+s*vmin jointly, then subtract bar_s*vmin. To make reciprocal dependence affine, for eta interval [elo,ehi] with A_low=1−ehi,A_high=1−elo>0, convex 1/(1−eta) is upper bounded by its secant slope sec=1/(A_low A_high), value w0=1/A_high+sec*(em−elo) at midpoint em. Multiplying by positive b at midpoint bm yields
 b/(1−η) <= w0*b +(sec bm)*η + Ucross−sec bm em,
 Ucross=outward upper of sec*(b−bm)*(η−em).
This follows exact expansion b[w0+sec(η−em)] and bound only its cross displacement. No joint convexity assumption. The extra positive numerator slope contribution b*a*vmin/(A0 u D) is thus bounded by fnum times this affine expression, fnum=a*vmin/(u D)>=0. Add HALF its three coefficients to bs,es,cs in fUTanAff. Divide resulting 2W by den, subtract bar_s*vmin; keep min with prior offsets. Since bar_s chosen exact outward number and vmin fixed, subtraction safe; all affine coeffs outward enclosed. This yields better line by coupling actual positive nil energy and b/eta slope, rather than independent slope upper times full v.
In the specific ±.0005 witness box, prototype with both offset and slope coupling returns code8 (pruned), while ±.001 still survives. Offset alone did not prune. No broad coverage claim. Independent mathematical and source audit subsequently passed.

## 4. Exact source delta (affine-g endpoint base)
Replace ldEntropyExtra by following; add t argument to function entropyLines signature and both call sites (test calls entropyLines, entropyLines calls ldEntropyExtra). All other source unchanged. `ldLower` must return numeric lower as in affine-g source; if combining newer leftover object-valued version use .lo explicitly. Prototype uses existing c/P constants; no mixing.
```js
function ldEntropyExtra(lines,b1,b2,e,t,rawU1,rawU2,ucap){
 const A0=sub(rat(1),e),ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 if(ucap<=0n||ucap>S)return;
 const jl=ldLower(b1,b2,e,t,rawU1,rawU2,ucap);let vmin=0n;
 for(let [aa,bb] of lines)if(aa>0n)vmin=max(vmin,fl((jl-bb)*S,aa));vmin=min(vmin,A0[1]);
 for(let [j,bj,raw,req,qj,u] of [[1,b1,rawU1,REQ1,Q1,rat(1)],[2,b2,rawU2,REQ2,Q2,point(ucap)]]){
   const cap=mul(A0,u),kq=div(ldK(qj),LD_P);
   const Qconst=add(sub(bj,ldTheta(A0,e,u)),ldConst());
   const E=add(sc(point(max(0n,raw-req)),2),sc(mul(bj,log(u)),j)); // 2 deltaRaw+j*b_j ln u
   for(let {mu,a,D,logD} of tang){
      const den=sub(mu,kq);if(den[0]<=0n)continue;
      const slope=div(mul(bj,a),mul(mul(cap,D),den));
      const lnConst=add(sub(logD,rat(1)),div(rat(1),D));
      const off=div(add(sub(E,div(Qconst,LD_P)),mul(bj,lnConst)),den);
      const bs=sc(add(sub(lnConst,div(rat(1),LD_P)),sc(log(u),j)),1,2);
      const es=div(sub(rat(1),u),sc(LD_P,2)),cs=sub(div(sub(u,ldConst()),sc(LD_P,2)),point(req));
      const wa=point(fUTanAff(j,bj,e,t,bs,es,cs));const offA=div(sc(wa,2),den);
      let ob=min(off[1],offA[1]);
      if(vmin>0n){
       const bm=point(fl(bj[0]+bj[1],2n)),em=point(fl(e[0]+e[1],2n)),elo=point(e[0]),al=point(A0[0]),ah=point(A0[1]);
       const sec=div(rat(1),mul(al,ah)),w0=add(div(rat(1),ah),mul(sec,sub(em,elo))),cross=point(mul(sec,mul(sub(bj,bm),sub(e,em)))[1]);
       const SB=w0,SE=mul(sec,bm),SC=sub(cross,mul(SE,em)),fnum=div(mul(a,point(vmin)),mul(u,D));
       const wc=point(fUTanAff(j,bj,e,t,add(bs,sc(mul(fnum,SB),1,2)),add(es,sc(mul(fnum,SE),1,2)),add(cs,sc(mul(fnum,SC),1,2))));
       const oc=sub(div(sc(wc,2),den),mul(point(slope[1]),point(vmin)))[1];ob=min(ob,oc);
      }
      lines.push(makeLine(slope,add(point(ob),j===1?rat(0):ell)));
   }
 }
}


```
The [exact rational witness checker](evidence/q33-interval-witness-exact.js) verifies the listed fractions against the chosen envelope, all linear and spectral rows, exact rank lower and interval bounds. The [original box checker](evidence/q33-entropy-box-base.js) and [enhanced checker](evidence/q33-entropy-box-enhanced.js) replay the center and the two boxes using the same exact fixed-point primitives. All three diagnostic scripts have native receipts. No claim of full q33 closure.
