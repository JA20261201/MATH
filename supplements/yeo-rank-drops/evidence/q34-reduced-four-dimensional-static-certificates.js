
const S=1000000000n; const Z=0n, ONE=S;
function fl(a,b){if(b<=0n)throw Error("bad denominator");let q=a/b;return a<0n&&a%b!==0n?q-1n:q}
function ce(a,b){return -fl(-a,b)}
function rat(a,b=1){a=BigInt(a);b=BigInt(b);return [fl(a*S,b),ce(a*S,b)]}
function add(a,b){return [a[0]+b[0],a[1]+b[1]]}
function neg(a){return [-a[1],-a[0]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){let A=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=A.reduce((x,y)=>x<y?x:y),hi=A.reduce((x,y)=>x>y?x:y);return [fl(lo,S),ce(hi,S)]}
function sc(a,n,d=1){n=BigInt(n);d=BigInt(d);return n>=0n?[fl(a[0]*n,d),ce(a[1]*n,d)]:[fl(a[1]*n,d),ce(a[0]*n,d)]}
function div(a,b){if(b[0]<=0n)throw Error("nonpositive interval divisor");let A=[];for(let x of a)for(let y of b)A.push([fl(x*S,y),ce(x*S,y)]);return [A.map(x=>x[0]).reduce((x,y)=>x<y?x:y),A.map(x=>x[1]).reduce((x,y)=>x>y?x:y)]}
function isqrt(n){if(n<0n)throw Error("negative sqrt");if(n<=1n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function sqrt(a){if(a[1]<0n)throw Error("negative sqrt box");let lo=isqrt((a[0]<0n?0n:a[0])*S),hi=isqrt(a[1]*S);return [lo,hi*hi===a[1]*S?hi:hi+1n]}
function point(x){return [x,x]}
const lncache=new Map();
function lnMant(p,q){let t=[fl((p-q)*S,p+q),ce((p-q)*S,p+q)];let v=t,t2=mul(t,t),res=[0n,0n];for(let i=0;i<12;i++){res=add(res,sc(v,2,2*i+1));v=mul(v,t2)}return [res[0],res[1]+1n]}
const LN2=lnMant(2n,1n);
function lnP(x){if(x<=0n)throw Error("log nonpositive");let old=lncache.get(x);if(old!==undefined)return old;let p=x,q=S,k=0;while(p<q){p*=2n;k--}while(p>=2n*q){q*=2n;k++}let y=add(lnMant(p,q),sc(LN2,k));if(lncache.size<200000)lncache.set(x,y);return y;}
function log(a){return [lnP(a[0])[0],lnP(a[1])[1]]}
function expP(x){if(x<0n){let v=expP(-x);return div(rat(1),v)}let k=0,den=1n;while(x>den*S){den*=2n;k++}let y=[fl(x,den),ce(x,den)],term=rat(1),res=term;for(let i=1;i<=16;i++){term=sc(mul(term,y),1,i);res=add(res,term)}res=[res[0],res[1]+1n];for(let i=0;i<k;i++)res=mul(res,res);return res}
function max(a,b){return a>b?a:b}function min(a,b){return a<b?a:b}
const REQ1=rat(34*6931,16*10000)[0],REQ2=rat(32*6931,16*10000)[0],EULER=rat(2719,1000);
function upperTimes(a,b){return b>=0n?ce(a[1]*b,S):ce(a[0]*b,S)}
function fU(j,b,e,t){
 let z=div(rat(1),b),sq=sqrt(z),lp=log(b),ee=sub(rat(1),e);
 let base_inner=add(add(log(add(rat(4),sq)),sc(lp,-(j+1),2)),sc(log(ee),j,2))[1];
 let ub=upperTimes(b,base_inner);
 let ss=mul(ee,add(rat(16),mul(add(scaleT(t),ee),z)));
 if(ss[0]<=0n)return ub;
 let S0=add(sqrt(ss),mul(e,sq));if(S0[0]<=0n)return ub;
 let penalty=div(mul(sc(EULER,8),e),mul(S0,S0));
 let f2=add(add(add(log(S0),sc(lp,-(j+1),2)),sc(log(ee),j,2)),penalty)[1];

 let L=point(sc(add(point(S0[1]),sqrt(add(mul(point(S0[1]),point(S0[1])),mul(sc(EULER,64),e)))),1,2)[1]);
 let better=add(add(add(add(log(L),sub(div(S0,L),rat(1))),div(mul(sc(EULER,8),e),mul(L,L))),sc(lp,-(j+1),2)),sc(log(ee),j,2))[1];
 return min(min(ub,upperTimes(b,f2)),upperTimes(b,better));
}
function scaleT(t){return sc(t,8)}
function fF(j,b,e,t){
 let D=sub(add(sub(rat(1),e),b),sc(t,2));if(D[1]<=0n)return -100n*S;
 let tt=[max(0n,t[0]),max(0n,t[1])],ee=sub(rat(1),e);
 let ss=mul(ee,add(sub(rat(17),e),scaleT(tt))),S10=sqrt(ss),S1=add(S10,e);
 let c=div(add(div(mul(ee,add(sub(rat(1),e),scaleT(tt))),sc(S10,2)),sc(e,1,2)),S1);
 let L=add(sub(sc(log(S1),2),sc(c,2)),add(sc(log(ee),j),add(point(lnP(D[1])[1]),div(mul(EULER,e),ee))));
 let xp=ce(L[1],BigInt(j+2))-S;
 let ex=expP(xp)[1];return c[1]+ce(BigInt(j+2)*ex,2n)
}


const names=["g","x","y","v0","v1","j0","u2","me","mo","te","to","alpha","V","L1","p0","B","pplus","E0","eta0","a1","c1","c2","w1","w2","slack"],N=names.length;
const zI=rat(0),oneI=rat(1);
function C(x){return Array.from({length:N+1},(_,i)=>i===N?x:zI)}
function E(name){let z=C(zI);z[names.indexOf(name)]=oneI;return z}
function sum(...a){return a.reduce((x,y)=>x.map((v,i)=>add(v,y[i])),C(zI))}
function scale(x,c){return x.map(y=>mul(y,c))}
function minus(x,y){return sum(x,scale(y,rat(-1)))}
function midI(x){return Number(x[0]+x[1])/2e9}
function evFloat(x,z){return midI(x[N])+x.slice(0,N).reduce((a,v,i)=>a+midI(v)*z[i],0)}
function evExact(x,z){return x.slice(0,N).reduce((a,v,i)=>add(a,mul(v,z[i])),x[N])}
const vars=Object.fromEntries(names.map(n=>[n,E(n)]));
function variable(s){return vars[s]}
function buildOuter(o){
 const oi=x=>Array.isArray(x)?x.map(BigInt):rat(x,1000000000); const b=o.b.map(oi),eta=oi(o.e),tau=oi(o.t),A0=sub(rat(1),eta),q=[34,32],rqs=q.map(qj=>sc(LN2,qj,16));
 const gamma=o.gamma==null?null:rat(o.gamma,1000000000),z=vars,one=C(rat(1));
 const v=[z.v0,z.v1],u=[one,z.u2],te=minus(z.te,one),to=minus(z.to,one);
 const ell=b.map(x=>sub(b[0],x)),zz=ell.map(x=>minus(z.j0,C(x)));
 const Aenergy=minus(minus(C(A0),scale(z.g,rat(16))),v[0]),Senergy=sum(z.x,z.y);
 const rows=[],logs=[],dom=[],cuts=[];
 function le(lhs,rhs,name,margin=false,meta=null){let d=minus(lhs,rhs);if(margin)d=sum(d,z.slack);let a=d.slice(0,N).map(v=>v[0]),bb=-d[N][0];rows.push({a,b:bb,name,meta});dom.push({lhs:d,name,margin});}
 function eq(lhs,rhs,name){le(lhs,rhs,name+"+");le(rhs,lhs,name+"-")}
 function logRule(lhs,base,terms,name){logs.push({lhs,base,terms,name});}
 function tangent(rule,anchors,tag,extra=null,meta=null){let rhs=extra?sum(rule.base,extra):rule.base;for(let i=0;i<rule.terms.length;i++){let [w,arg]=rule.terms[i],t=anchors[i];rhs=sum(rhs,scale(sum(C(sub(log(t),rat(1))),scale(arg,div(rat(1),t))),w))}let d=minus(sum(rule.lhs,z.slack),rhs);rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:rule.name+tag,meta});}
 function anchored(rule){let an=rule.terms.map(([w,arg])=>rat(5,4));tangent(rule,an,"@start")}
 // Coherent linear domain and common orbit variables
 le(sum(z.g,scale(z.slack,rat(0))),C(rat(1,16)),"g bound");
 le(Senergy,Aenergy,"energy",true);
 le(scale(z.slack,rat(0)),Aenergy,"energy nonnegative");
 le(z.j0,minus(C(b[0]),z.g),"j0 dimension");
 le(C(ell[1]),z.j0,"J2 nonneg");
 le(v[0],C(A0),"v0");
 le(v[1],v[0],"v1");le(z.u2,one,"u2");
 le(C(div(b[1],b[0])),z.u2,"u2 order");
 le(scale(minus(one,z.u2),A0),minus(v[0],v[1]),"bottom nil1");
 le(v[1],scale(z.u2,A0),"v1 cap");
 eq(sum(z.me,z.mo),minus(minus(C(b[0]),z.g),z.j0),"common degree");
 le(z.me,z.x,"even energy degree");le(z.mo,z.y,"odd energy degree");
 le(te,z.x,"Te upper");le(scale(te,rat(-1)),z.x,"Te lower");
 le(to,z.y,"To upper");le(scale(to,rat(-1)),z.y,"To lower");
 eq(sum(scale(z.g,rat(-4)),te,to),C(tau),"trace");
 le(scale(te,rat(2)),z.x,"even trace basic");
 le(sum(te,scale(z.me,rat(6525,10000)),scale(z.alpha,LN2)),z.x,"even trace strong",true);
 le(scale(to,rat(2)),sum(z.y,z.pplus),"odd trace plus");
 le(z.pplus,z.mo,"plus degree");
 if(gamma!==null)le(C(gamma),z.pplus,"plus geom");

 // Shared singular group caps at b3,b2,b1 (spectral joint-quotas theorem).
 const ng=[minus(C(b[0]),z.j0),zz[1],C(ell[1])];
 const Eg=[z.E0,minus(scale(z.u2,A0),z.E0),scale(minus(one,z.u2),A0)];
 le(z.E0,scale(z.u2,A0),"group E0 cap");
 le(minus(C(A0),z.E0),v[0],"group nil budget");
 // Common group values
 for(let j=0;j<2;j++){
  le(minus(minus(C(rat(1,8)),scale(z.g,rat(2))),scale(zz[j],rat(4,q[j]))),z.alpha,"alpha_"+j,true);
  le(minus(scale(minus(C(rat(1,16)),z.g),rat(q[j])),scale(zz[j],rat(2))),z.V,"V_"+j,true);
 }
 le(sum(z.V,scale(z.alpha,rat(276,100))),scale(z.x,div(rat(1439,1000),LN2)),"scalar",true);
 le(sum(z.V,scale(z.alpha,rat(9818,1000)),scale(sum(te,z.me),div(rat(5),LN2))),scale(z.x,div(rat(775,100),LN2)),"joint scalar",true);
 // All-root / even-only perspective logs via linear tangents
 const M=sum(z.me,z.mo);
 for(let t of [rat(4,5),rat(1),rat(11,10),rat(12,10),rat(13,10),rat(14,10),rat(15,10),rat(2)]){
  const LC=mul(t,sub(log(t),rat(1)));
  le(scale(z.alpha,mul(sc(t,2),LN2)),sum(Senergy,scale(M,LC)),"norm tangent all",true);
  le(scale(z.alpha,mul(sc(t,2),LN2)),sum(z.x,scale(z.me,LC)),"norm tangent even",true);
 }
 // Common discriminant and D1 skew

 le(z.eta0,C(eta),'eta split');
 let aw=[z.a1],cw=[z.c1,z.c2],ww=[z.w1,z.w2];
 le(cw[0],z.eta0,"angle projected energy");le(cw[1],cw[0],"angle projected monotone");le(ww[0],C(eta),"angle restricted energy");
 le(ww[1],ww[0],"angle restricted monotone");
 le(z.B,sum(scale(z.L1,rat(2)),scale(z.p0,sc(LN2,4)),scale(z.eta0,rat(1,16))),"glue");
 for(let rho of [1,2,4,8,16,32,64,128,256,512]){
  le(minus(scale(z.p0,add(rat(1),log(rat(rho)))),scale(z.eta0,rat(rho))),scale(z.L1,rat(2)),"skew tangent");
 }
 for(let pp of [rat(0),rat(1,50),rat(1,10),rat(1,2)]){let t=add(b[0],pp);le(sum(C(sub(mul(t,log(t)),mul(add(rat(1),log(t)),pp))),scale(z.p0,add(rat(1),log(t)))),z.B,"rank-M tangent");}
 // Need modest bounds for free variables, all are obvious except B/p0/L1 which already upper via U1 etc.
 le(z.slack,C(rat(1)),"slack cap");
 // Use exact point raw fU upper (safe necessary relaxation).
 let U=b.map((bj,j)=>fU(j+1,bj,eta,tau)),F=b.map((bj,j)=>fF(j+1,bj,eta,tau));
 le(aw[0],C(point(max(0n,U[1]-rqs[1][0]))),"angle coarse cap");
 // coarse filters before optional fixed gamma sharper filter
 for(let j=0;j<2;j++){le(C(rqs[j]),C(point(F[j])),"filtered coarse"+j,true);}
 // add log rules for unfiltered variational constraints at finite tilt choices (and dynamically later)
 let rulespec=[];
 function addRaw(j,ts){
  let bj=b[j],l=ell[j],mus=ts.map(log),lhs=scale(zz[j],mus.reduce(add,rat(0)));
  if(j===0)lhs=sum(lhs,scale(z.L1,rat(2)));
  let terms=ts.map((t,i)=>[bj,sum(u[j],scale(v[i],div(sub(t,rat(1)),A0)))]);
  logRule(lhs,C(sc(sub(point(U[j]),rqs[j]),2)),terms,"raw"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 function addNested(j,ts){
  if(j===0)return;
  const bj=b[j],mus=ts.map(log),lhs=sum(scale(z.L1,rat(2)),scale(z.eta0,rat(-j,16)),...mus.map((mu,i)=>scale(zz[i],mu)));
  let base=sc(sub(point(U[j]),rqs[j]),2);
  base=add(base,mul(sc(LN2,4),ell[j])); // eta0 term retained in lhs
  // sum b_i ln(A0/b_i) - (j+1)b_j ln(A0/b_j)
  for(let i=0;i<=j;i++)base=add(base,mul(b[i],log(div(A0,b[i]))));
  base=sub(base,sc(mul(bj,log(div(A0,bj))),j+1));
  let terms=ts.map((t,i)=>[b[i],sum(u[i],scale(v[i],div(sub(t,rat(1)),A0)))]);
  logRule(lhs,C(base),terms,"nested"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 function addFirstJoint(t0,t1){
  let m0=log(t0),m1=log(t1);
  let lhs=sum(scale(z.j0,m1),scale(z.L1,rat(2)),C(mul(sub(m0,m1),ell[1])));
  let arg=sum(one,scale(v[0],div(sub(t1,rat(1)),A0)),scale(minus(one,z.u2),sub(t0,t1)));
  logRule(lhs,C(sc(sub(point(U[0]),rqs[0]),2)),[[b[0],arg]],"joint1:"+[t0,t1].map(x=>midI(x)).join(","));
 }
 function addCommonM1(t){
  let mu=log(t),lhs=sum(scale(z.B,rat(-1)),scale(z.j0,mu),scale(z.p0,add(rat(1),log(b[0]))));
  let base=C(neg(mul(b[0],log(b[0])))),arg=sum(one,scale(sum(z.v0,C(eta)),sub(t,rat(1))));
  logRule(lhs,base,[[b[0],arg]],"commonM1:"+midI(t));
 }
 function addCommon(j,ts) {
  if(j===0||b[j][0]<rat(3,5)[1])return;
  // choose all e^mu <=3/2 to guarantee monotone rank condition
  let bj=b[j],mus=ts.map(log),lhs=sum(scale(z.B,rat(-2)),scale(zz[j],mus.reduce(add,rat(0))));
  // B >= .5[(j+1)b ln b + z sum mu - b sum ln(a_i+c_i*(tilt-1))]
  let base=C(sc(mul(bj,log(bj)),-(j+1)));
  let terms=ts.map((t,i)=>{
    let total=scale(u[j-1],A0),nil=v[i];
    if(i===j){total=sum(total,C(eta));nil=sum(nil,C(eta))}
    return [bj,sum(total,scale(nil,sub(t,rat(1))))];
  });
  logRule(lhs,base,terms,"common"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 let tilts=[rat(1),rat(3,2),rat(2),rat(3)];
 for(let t of tilts)addCommonM1(t);
 for(let j=0;j<2;j++)for(let t of tilts){let ts=Array(j+1).fill(t);addRaw(j,ts);addNested(j,ts); if(j>=1&&t[1]<=rat(3,2)[0])addCommon(j,ts);}
 for(let a of [rat(1),rat(3,2),rat(2)])for(let t0 of [a,rat(3)]){if(t0[0]<a[1])continue;addFirstJoint(t0,a)}
 // Optional fixed gamma: stronger +1 filter raw at beta and extra entropy. Need valid exact stack upper.
 if(gamma!==null)for(let j=0;j<2;j++){
  let beta=sub(b[j],gamma),D=sub(add(A0,b[j]),sc(tau,2)),Arem=sub(A0,gamma);
  if(beta[0]<=0n||D[0]<=0n||Arem[0]<=0n){le(C(rat(1)),C(rat(0)),"empty filtered domain");continue}
  let zb=div(rat(1),beta),sq=sqrt(zb),Sg=add(sqrt(mul(A0,add(rat(16),mul(sub(add(A0,sc(tau,8)),sc(gamma,9)),zb)))),mul(eta,sq));
  // if radical impossible we can omit this optional bound; sqrt clamps lower only, hi negative throws.
  let L=point(sc(add(point(Sg[1]),sqrt(add(mul(point(Sg[1]),point(Sg[1])),mul(sc(EULER,64),eta)))),1,2)[1]);
  let raw=mul(beta,add(add(add(add(add(log(L),sub(div(Sg,L),rat(1))),div(mul(sc(EULER,8),eta),mul(L,L))),sc(log(zb),j+3,2)),sc(log(Arem),j+1,2)),sc(log(D),1,2)));
  let ub=min(raw[1],F[j]); // F[j] coarse no defect; if using variational defect, must use raw not min with a different bound
  le(C(rqs[j]),C(point(ub)),"filtered actual rank"+j,true);
  let xi=minus(Aenergy,Senergy);
  for(let t of tilts){let mu=log(t),lhs=scale(minus(z.pplus,C(gamma)),mu),arg=sum(one,scale(xi,div(sub(t,rat(1)),D)));logRule(lhs,C(sc(sub(raw,rqs[j]),2)),[[beta,arg]],"filtered nil1"+j+":"+midI(t));}
 }
 // all logs positive (relax >=0)
 for(let rule of logs){for(let [w,arg] of rule.terms){let d=scale(arg,rat(-1));rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:"log domain"});}anchored(rule)}

 // Candidate-dependent affine duals of group log-volume caps, exact for any nonnegative multipliers.
 function skewProjection(lambda,mu,ratio=null){
  let t=sub(log(mu),log(lambda)),over=sum(C(ell[1]),scale(aw[0],rat(2)));
  if(ratio!==null){
   // m1 <= (1-C)ell + C p0 + 2exp(-2ratio)a1
   let ee=expP(sc(ratio,-2)[0]),D=sub(rat(1),mul(add(rat(1),sc(ratio,2)),ee));
   over=sum(C(mul(sub(rat(1),D),ell[1])),scale(z.p0,D),scale(aw[0],sc(ee,2)));
  }
  return {lhs:scale(cw[0],sub(mu,lambda)),rhs:sum(scale(z.L1,rat(2)),scale(z.eta0,mu),scale(z.p0,neg(add(rat(1),log(mu)))),scale(over,t)),meta:{type:"skewProjection",lambda,mu,ratio}}
 }
 function cancelB(k,uu,vv){
  // theta=u(1-v)/(u+v), all exact intervals; u>0, 0<v≤1.
  const h=div(mul(uu,sub(rat(1),vv)),add(uu,vv)),oh=sub(rat(1),h);
  let a=add(rat(1),sub(mul(h,uu),mul(oh,vv))),b=mul(oh,vv),c=div(oh,vv);
  let out=sum(scale(cw[k],a),scale(z.eta0,b),scale(minus(C(eta),z.eta0),c));out.meta={type:"cancelB",k,uu,vv};return out;
 }
 function exactI(x){let a=x.map(BigInt);if(a[0]!==a[1])throw Error("not frozen exact scalar");return a}
 function positiveI(x){let a=exactI(x);if(a[0]<=0n)throw Error("nonpositive multiplier");return a}
 function parseDecimal(t){let a=t.split(".");if(a.length===1)return rat(BigInt(t));let den=10n**BigInt(a[1].length),num=BigInt(a[0])*den+BigInt(a[1]);return rat(num,den)}
 function topFixed(meta){
  let H=C(rat(0));for(let i=0;i<meta.groups.length;i++){let g=meta.groups[i],lam=positiveI(meta.lams[i]);H=sum(H,scale(Eg[g],lam),scale(ng[g],neg(add(rat(1),log(lam)))))}return H;
 }
 function graphFixed(meta){
  const j=meta.j,bj=b[j],zb=div(rat(1),bj),sq=sqrt(zb),w=ww[j],k=positiveI(meta.k),L=positiveI(meta.L);
  let ss=mul(A0,add(rat(16),mul(add(A0,sc(tau,8)),zb))),sb=C(sqrt(ss));
  if(meta.h!==null){
   if(j!==0)throw Error("j1 radical anchor only");
   let h=positiveI(meta.h),rad=mul(A0,add(rat(16),mul(add(mul(A0,h),sc(tau,8)),zb)));
   if(rad[0]<=0n)throw Error("invalid radical anchor");
   let rt=sqrt(rad),d=div(mul(mul(A0,A0),zb),sc(rt,2));sb=sum(C(sub(rt,mul(d,h))),scale(z.u2,d));
  }
  let Sa=sum(sb,scale(sum(scale(minus(C(eta),z.eta0),k),scale(w,div(rat(1),k))),sc(sq,1,2)));
  return sum(scale(z.eta0,rat(1,32)),scale(sum(C(add(sub(log(L),rat(1)),add(sc(log(bj),-(j+2),2),sc(log(A0),j+1,2)))),scale(Sa,div(rat(1),L)),scale(w,div(sc(EULER,8),mul(L,L)))),bj));
 }
 function frozenRow(row){
  let M=row.meta;if(!M)return rows[row.i];
  switch(M.type){
    case "skewProjection":{
     let la=positiveI(M.lambda),mu=positiveI(M.mu),t=M.ratio===null?null:exactI(M.ratio);
     if(la[1]>mu[0]||(t&&t[0]<0n))throw Error("skew ordering");
     let J=skewProjection(la,mu,t);le(J.lhs,J.rhs,row.name);break;
    }
    case "cancelB":{
     let uu=positiveI(M.uu),vv=positiveI(M.vv);if(vv[1]>S)throw Error("complement v>1");
     le(ww[M.k],cancelB(M.k,uu,vv),row.name);break;
    }
    case "m1split":{
     let aa=M.aa.map(positiveI),ap=positiveI(M.ap),amax=aa.reduce((a,b)=>a[1]>b[1]?a:b);
     let H=sum(scale(z.eta0,ap),scale(z.p0,neg(add(rat(1),log(ap)))),scale(minus(C(eta),z.eta0),amax));
     for(let i=0;i<3;i++)H=sum(H,scale(Eg[i],aa[i]),scale(ng[i],neg(add(rat(1),log(aa[i])))));
     le(scale(z.B,rat(-1)),H,row.name,true);break;
    }
    case "anglegraph":{
     let [pre,ts]=M.ruleName.split(":");if(!pre.startsWith("nested"))throw Error("unexpected rule");
     let j=Number(pre.slice(6));let tilt=ts.split(",").map(parseDecimal);if(tilt.some(t=>t[0]<S||t[0]!==t[1]))throw Error("invalid tilt");
     addNested(j,tilt);let rule=logs.at(-1);if(rule.name!==M.ruleName||j!==M.tr)throw Error("rule mismatch");
     let G=graphFixed(M.graph),ex=scale(minus(G,C(point(U[j]))),rat(2));tangent(rule,M.anchors.map(positiveI),"@anglegraph",ex);break;
    }
    case "rawAngle":{
     let G=graphFixed(M.graph),Htop=topFixed(M.top);
     let rawbase=sub(sc(neg(rqs[1]),2),sc(mul(b[1],log(div(A0,b[1]))),2));
     le(scale(aw[0],rat(2)),sum(C(rawbase),scale(G,rat(2)),scale(Htop,rat(2))),row.name);break;
    }
    default: throw Error("unknown frozen recipe "+M.type)
  }
  return rows.at(-1)
 }
 function caps(){
  let a=A0[1],l=max(0n,U[0]-rqs[0][0]),p=2n*l+eta[1],Bb=2n*l+mul(sc(LN2,4),point(p))[1]+sc(eta,1,16)[1],spec=div(mul(rat(1439,1000),point(a)),LN2)[1];
  let map={g:rat(1,16)[1],x:a,y:a,v0:a,v1:a,j0:b[0][1],u2:S,me:a,mo:a,te:S+a,to:S+a,alpha:div(point(spec),rat(276,100))[1],V:spec,L1:l,p0:p,B:Bb,pplus:a,E0:a,eta0:eta[1],a1:max(0n,U[1]-rqs[1][0]),c1:eta[1],c2:eta[1],w1:eta[1],w2:eta[1],slack:S};
  return names.map(n=>map[n])
 }
 return {rows,logs,dom,outer:o,U:U.map(String),F:F.map(String),caps,frozenRow};
}

const CERTS=[{"i":2,"outer":{"b":[[1157700000,1158300000],[1134700000,1135300000]],"e":[100000,700000],"t":[249700000,250300000],"gamma":null},"cert":{"ok":true,"obj":0.006090094255338201,"support":[{"i":1,"name":"energy","y":["2774569875573139159144605007921969999038","31984397657574285900469647977267772050083"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"999900000"},{"i":12,"name":"common degree-","y":["1063447056651974374688296888461247946550","31984397657574285900469647977267772050083"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1157700000"},{"i":14,"name":"odd energy degree","y":["1063447056651974374688296888461247946550","31984397657574285900469647977267772050083"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["1711122818921164784456308119460722052488","31984397657574285900469647977267772050083"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["1711122818921164784456308119460722052488","31984397657574285900469647977267772050083"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2249700000"},{"i":21,"name":"even trace basic","y":["323837881134595204884005615499737052969","31984397657574285900469647977267772050083"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":27,"name":"alpha_0","y":["2514159670139030338530311240526000000000","31984397657574285900469647977267772050083"],"a":["-2000000000","0","0","0","0","-117647059","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-124929411"},{"i":28,"name":"V_0","y":["533925195632333282808429174495500000000","31984397657574285900469647977267772050083"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2123800000"},{"i":31,"name":"scalar","y":["386500127596942169464840804005500000000","31984397657574285900469647977267772050083"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["147425068035391113343588370490000000000","31984397657574285900469647977267772050083"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":49,"name":"eta split","y":["10150787776956461628666309936375125000000","31984397657574285900469647977267772050083"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0"],"b":"700000"},{"i":54,"name":"glue","y":["2367783997359915988497347125618000000000","31984397657574285900469647977267772050083"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","-2772588764","1000000000","0","0","-62500000","0","0","0","0","0","0"],"b":"0"},{"i":58,"name":"skew tangent","y":["1250350159640183359923153217628000000000","31984397657574285900469647977267772050083"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","3079441528","0","0","0","-8000000000","0","0","0","0","0","0"],"b":"0"},{"i":76,"name":"commonM1:1.5@start","y":["2367783997359915988497347125618000000000","31984397657574285900469647977267772050083"],"a":["0","0","0","-463320000","0","405465106","0","0","0","0","0","0","0","0","1146435276","-1000000000","0","0","0","0","0","0","0","0","1000000000"],"b":"-142396604"},{"i":124,"name":"joint1:1.5,1.5@start","y":["3618134157000099348420500343246000000000","31984397657574285900469647977267772050083"],"a":["0","0","0","-463644553","0","405465106","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"129194008"}],"rhs":["-194787996434844215929176340587888029249092400000","31984397657574285900469647977267772050083"],"left":[["26992386236425519016903401302234160248010000000000","31984397657574285900469647977267772050083"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["12342498091336851400209622066302969999038000000000","31984397657574285900469647977267772050083"]]}},{"i":4,"outer":{"b":[[1158253400,1160253400],[1142730700,1144730700]],"e":[53385000,55385000],"t":[208181000,210181000],"gamma":null},"cert":{"ok":true,"obj":0.00016679602189993844,"support":[{"i":1,"name":"energy","y":["10328856821393499207839747226834443465710867884183317905687660646005789710145","103585780733977793922283343874041812793942620128991104446771216857552530275506"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"946615000","meta":null},{"i":6,"name":"v1","y":["6409631896926719008726281884677007227053029968318587583684827755792448953673","207171561467955587844566687748083625587885240257982208893542433715105060551012"],"a":["0","0","0","-1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0","meta":null},{"i":7,"name":"u2","y":["17063896602637978966963655093556717352367439213185760641803035568621028605269","207171561467955587844566687748083625587885240257982208893542433715105060551012"],"a":["0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000","meta":null},{"i":12,"name":"common degree-","y":["27285716562658314141260774108970072629519414245575085187404850328329869130435","621514684403866763533700063244250876763655720773946626680627301145315181653036"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1158253400","meta":null},{"i":14,"name":"odd energy degree","y":["27285716562658314141260774108970072629519414245575085187404850328329869130435","621514684403866763533700063244250876763655720773946626680627301145315181653036"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0","meta":null},{"i":17,"name":"To upper","y":["34687424365702681105777709252036588164745793059524822246721113547704869130435","621514684403866763533700063244250876763655720773946626680627301145315181653036"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000","meta":null},{"i":20,"name":"trace-","y":["34687424365702681105777709252036588164745793059524822246721113547704869130435","621514684403866763533700063244250876763655720773946626680627301145315181653036"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2208181000","meta":null},{"i":22,"name":"even trace strong","y":["5324969642477961844976212333141378082896675405719235294472131812500000000000","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"a":["0","-1000000000","0","0","0","0","0","652500000","0","1000000000","0","693147176","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"1000000000","meta":null},{"i":26,"name":"group nil budget","y":["1890856436724777371133893696280571930375784839312348732260206008295706903000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0"],"b":"-944615000","meta":null},{"i":27,"name":"alpha_0","y":["14867854052824901343859132196505423009293467661962253378417024906506250000000","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"a":["-2000000000","0","0","0","0","-117647059","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-124764705","meta":null},{"i":28,"name":"V_0","y":["2863085797182687368393112933214624985393090853872081500784924513167375000000","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2121000000","meta":null},{"i":31,"name":"scalar","y":["2399108808994623425064531304574820419977900651546724991432735979074125000000","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0","meta":null},{"i":32,"name":"joint scalar","y":["463976988188063943328581628639804565415190202325356509352188534093250000000","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252","meta":null},{"i":51,"name":"angle projected monotone","y":["2689921210286216591283795667495404332942011379545009377411616664701292200000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","-1000000000","1000000000","0","0","0"],"b":"0","meta":null},{"i":54,"name":"glue","y":["1954457352399209329387243779141533046918276590091560466552275012894500000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","-2772588764","1000000000","0","0","-62500000","0","0","0","0","0","0"],"b":"0","meta":null},{"i":284,"name":"KyFan skew projection","y":["99087091376412109268014553489524058457548156987874884772343411175000000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","1882472078","0","0","0","-2612411000","-1046272073","1509704000","0","0","0","0"],"b":"13750135","meta":{"type":"skewProjection","lambda":["1102707000","1102707000"],"mu":["2612411000","2612411000"],"ratio":["250000000","250000000"]}},{"i":290,"name":"fixed KyFan skew projection","y":["846776344028960574757812341344685301264139032249262237457090242492250000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","2261245028","0","0","0","-4000000000","-1681660100","3000000000","0","0","0","0"],"b":"22100421","meta":{"type":"skewProjection","lambda":["1000000000","1000000000"],"mu":["4000000000","4000000000"],"ratio":["250000000","250000000"]}},{"i":415,"name":"nested1:1.695359,1.666742@anglegraph","y":["2900320787804582013413070673975742406639963779328697588781708666561750000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","-576199711","-552493359","1038765328","-782751819","0","0","0","0","0","0","2000000000","0","0","0","0","322868330","0","0","0","0","-2372131604","1000000000"],"b":"-630157057","meta":{"type":"anglegraph","tr":1,"ruleName":"nested1:1.695359,1.666742","anchors":[["1482293000","1482293000"],["1462444000","1462444000"]],"graph":{"j":1,"k":["1969990000","1969990000"],"L":["4697923000","4697923000"],"h":null}}},{"i":419,"name":"M1 split p0 eta0","y":["1954457352399209329387243779141533046918276590091560466552275012894500000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","501420514","-2740475","0","0","0","0","0","0","0","1697457870","-1000000000","0","540326000","-638403000","0","0","0","0","0","1000000000"],"b":"435925101","meta":{"type":"m1split","aa":[["829911000","829911000"],["1370237000","1370237000"],["1370237000","1370237000"]],"ap":["2008640000","2008640000"]}},{"i":430,"name":"complement Young U W1","y":["5950800100735211233030515900977954668286583944874140535856832300000000000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","636060450","0","0","-452026814","0","1000000000","0"],"b":"69124073","meta":{"type":"cancelB","k":1,"uu":["508058000","508058000"],"vv":["700259000","700259000"]}},{"i":432,"name":"fixed complement U W1","y":["2741050213757158113302738856404881904779464573174534701989614062813962079800","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000","0"],"b":"55385000","meta":{"type":"cancelB","k":1,"uu":["250000000","250000000"],"vv":["1000000000","1000000000"]}},{"i":440,"name":"raw angle upper","y":["763831023939657681954714138600295669309067132047615425361854998388250000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],"a":["0","0","0","0","0","1011780054","-2605794442","0","0","0","0","0","0","0","0","0","0","1092928000","385368330","2000000000","0","0","0","-2372131604","0"],"b":"-1449051488","meta":{"type":"rawAngle","graph":{"j":1,"k":["1969990000","1969990000"],"L":["4697923000","4697923000"],"h":null},"top":{"groups":[0,1],"lams":[["829911000","829911000"],["1376375000","1376375000"]]}}}],"rhs":["-25916584347685619030220312307125722872805790413920999597148203877221096191869978500","155378671100966690883425015811062719190913930193486656670156825286328795413259"],"left":[["49559311242873636781844115015504205887491581454318467634284091069686034963768750000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["18658871647456620255260711531893180874072449236653800899664149250906144855072500000000","51792890366988896961141671937020906396971310064495552223385608428776265137753"]]}},{"i":5,"outer":{"b":[[1233580000,1235580000],[1144340000,1146340000]],"e":[20425600,22425600],"t":[297465000,299465000],"gamma":null},"cert":{"ok":true,"obj":0.001931555421743738,"support":[{"i":1,"name":"energy","y":["2468177106152983461892330427261425442569751732881922","20027051526324816096571298737421029279228350442399389"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"979574400"},{"i":9,"name":"bottom nil1","y":["176679271229784673352761630661231488298297500000000","6675683842108272032190432912473676426409450147466463"],"a":["0","0","0","-1000000000","1000000000","0","-979574400","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-977574400"},{"i":12,"name":"common degree-","y":["800476481653710578034216613611703137822881061887338","20027051526324816096571298737421029279228350442399389"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1233580000"},{"i":14,"name":"odd energy degree","y":["800476481653710578034216613611703137822881061887338","20027051526324816096571298737421029279228350442399389"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["1667700624499272883858113813649722304746870670994584","20027051526324816096571298737421029279228350442399389"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["1667700624499272883858113813649722304746870670994584","20027051526324816096571298737421029279228350442399389"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2297465000"},{"i":21,"name":"even trace basic","y":["144537357140927050970649533339669861153998268184541","6675683842108272032190432912473676426409450147466463"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":29,"name":"alpha_1","y":["2144856393249042899121795274904164468959788739200000","20027051526324816096571298737421029279228350442399389"],"a":["-2000000000","0","0","0","0","-125000000","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-135905000"},{"i":30,"name":"V_1","y":["493345261401454247245649665048124054174442100000000","20027051526324816096571298737421029279228350442399389"],"a":["-32000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2174480000"},{"i":31,"name":"scalar","y":["42486184049470024563710102587108678803011300000000","2225227947369424010730144304157892142136483382488821"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["110969604956224026172258741764145944947340400000000","20027051526324816096571298737421029279228350442399389"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":49,"name":"eta split","y":["2837528765820506265941090725642620848717525000000000","20027051526324816096571298737421029279228350442399389"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0"],"b":"22425600"},{"i":54,"name":"glue","y":["1058027046067185395586692123488615175672336000000000","20027051526324816096571298737421029279228350442399389"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","-2772588764","1000000000","0","0","-62500000","0","0","0","0","0","0"],"b":"0"},{"i":57,"name":"skew tangent","y":["230950172953442264893076872327048533353167000000000","6675683842108272032190432912473676426409450147466463"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","2386294352","0","0","0","-4000000000","0","0","0","0","0","0"],"b":"0"},{"i":76,"name":"commonM1:1.5@start","y":["1058027046067185395586692123488615175672336000000000","20027051526324816096571298737421029279228350442399389"],"a":["0","0","0","-494232000","0","405465106","0","0","0","0","0","0","0","0","1209920507","-1000000000","0","0","0","0","0","0","0","0","1000000000"],"b":"-219274565"},{"i":100,"name":"raw1:1.5,1.5@start","y":["376670821653021034083783676187626250000000000000000","6675683842108272032190432912473676426409450147466463"],"a":["0","0","0","-469054838","-469054838","810930212","-1834144000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-1571009121"},{"i":126,"name":"joint1:3,1.5@start","y":["1750877564927512190265922740469760775731837000000000","20027051526324816096571298737421029279228350442399389"],"a":["0","0","0","-505569706","0","405465106","1480296000","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"1629543065"}],"rhs":["-12894453319071297501577132180608135617175159348528508534400","6675683842108272032190432912473676426409450147466463"],"left":[["25284398563446494637571145645821694490778904669801750000000000","20027051526324816096571298737421029279228350442399389"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["107175742675940399366397650840259468778456153618898000000000","225023050857582203332261783566528418867734274633701"]]}}];
function gcd2(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
function check(ok,what){if(!ok)throw Error(what)}
check(18n*S < 200n*3n**25n,"log tail");
let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;
check(2n*S<fac,"exp tail");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<EULER[0],"Euler upper");
let out=[];
for(let {i,outer,cert} of CERTS){
 check(outer.gamma===null,"static replay supports only unrestricted gamma");
 let d=buildOuter(outer),den=1n;let lhs=names.map(()=>0n),rhs=0n,base=0,adaptive=0;
 for(let row of cert.support){let p=BigInt(row.y[0]),q=BigInt(row.y[1]);check(q>0n&&p>=0n,"negative multiplier");den=den/gcd2(den,q)*q}
 for(let row of cert.support){
  let a=d.frozenRow(row);check(a.name===row.name,"name mismatch "+row.name);check(a.b===BigInt(row.b),"rhs mismatch "+row.name);
  check(a.a.length===row.a.length&&a.a.every((x,j)=>x===BigInt(row.a[j])),"coeff mismatch "+row.name);
  if(row.meta)adaptive++;else base++;
  let w=BigInt(row.y[0])*(den/BigInt(row.y[1]));
  for(let j=0;j<lhs.length;j++)lhs[j]+=w*a.a[j];
  rhs+=w*a.b;
 }
 check(lhs.every(x=>x>=0n)&&rhs<0n,"strict exact Farkas");
 check(BigInt(cert.rhs[0])*den===rhs*BigInt(cert.rhs[1]),"rhs identity");
 for(let j=0;j<lhs.length;j++)check(BigInt(cert.left[j][0])*den===lhs[j]*BigInt(cert.left[j][1]),"lhs identity");
 let gg=gcd2(rhs,den*S);
 out.push({i,outer,nrows:cert.support.length,base,adaptive,positiveLeft:lhs.filter(x=>x>0n).length,zeroLeft:lhs.filter(x=>x===0n).length,normalizedRHS:[String(rhs/gg),String(den*S/gg)],support:cert.support.map(x=>x.name),caps:d.caps().map(String)});
}
if(typeof console!=="undefined")console.log(JSON.stringify(out));else text(JSON.stringify(out));
