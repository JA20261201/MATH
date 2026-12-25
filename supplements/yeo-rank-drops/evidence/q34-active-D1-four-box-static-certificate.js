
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
 function le(lhs,rhs,name,margin=false){let d=minus(lhs,rhs);if(margin)d=sum(d,z.slack);let a=d.slice(0,N).map(v=>v[0]),bb=-d[N][0];rows.push({a,b:bb,name});dom.push({lhs:d,name,margin});}
 function eq(lhs,rhs,name){le(lhs,rhs,name+"+");le(rhs,lhs,name+"-")}
 function logRule(lhs,base,terms,name){logs.push({lhs,base,terms,name});}
 function tangent(rule,anchors,tag,extra=null){let rhs=extra?sum(rule.base,extra):rule.base;for(let i=0;i<rule.terms.length;i++){let [w,arg]=rule.terms[i],t=anchors[i];rhs=sum(rhs,scale(sum(C(sub(log(t),rat(1))),scale(arg,div(rat(1),t))),w))}let d=minus(sum(rule.lhs,z.slack),rhs);rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:rule.name+tag});}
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
 function D1active(lambda){let lhs=sum(C(mul(b[0],add(rat(1),log(lambda)))),scale(minus(z.eta0,one),lambda));return {lhs,rhs:scale(z.L1,rat(2))}}
 for(let lambda of [rat(1,2),rat(1),rat(11,10),rat(5,4),rat(3,2),rat(2),rat(3),rat(4)]){let J=D1active(lambda);le(J.lhs,J.rhs,"D1 active volume tangent")}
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
 function caps(){
  let a=A0[1],l=max(0n,U[0]-rqs[0][0]),p=2n*l+eta[1],Bb=2n*l+mul(sc(LN2,4),point(p))[1]+sc(eta,1,16)[1],spec=div(mul(rat(1439,1000),point(a)),LN2)[1];
  let map={g:rat(1,16)[1],x:a,y:a,v0:a,v1:a,j0:b[0][1],u2:S,me:a,mo:a,te:S+a,to:S+a,alpha:div(point(spec),rat(276,100))[1],V:spec,L1:l,p0:p,B:Bb,pplus:a,E0:a,eta0:eta[1],a1:max(0n,U[1]-rqs[1][0]),c1:eta[1],c2:eta[1],w1:eta[1],w2:eta[1],slack:S};
  return names.map(n=>map[n])
 }
 return {rows,logs,dom,outer:o,U:U.map(String),F:F.map(String),caps};
}

const CERTS=[{"i":0,"outer":{"b":[[1116421000,1118421000],[1074409000,1076409000]],"e":[47738000,49738000],"t":[213839000,215839000],"gamma":null},"cert":{"ok":true,"obj":0.012265816689815951,"support":[{"i":1,"name":"energy","y":["96529664060114385425109628382","836545222209022437411455725387"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"952262000"},{"i":12,"name":"common degree-","y":["35411377107914852063027973950","836545222209022437411455725387"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1116421000"},{"i":14,"name":"odd energy degree","y":["35411377107914852063027973950","836545222209022437411455725387"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["61118286952199533362081654432","836545222209022437411455725387"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["61118286952199533362081654432","836545222209022437411455725387"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2213839000"},{"i":21,"name":"even trace basic","y":["12853454922142340649526840241","836545222209022437411455725387"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":27,"name":"alpha_0","y":["86470266443926675154400000000","836545222209022437411455725387"],"a":["-2000000000","0","0","0","0","-117647059","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-124764705"},{"i":28,"name":"V_0","y":["56328397607996373398500000000","2509635666627067312234367176161"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2121000000"},{"i":31,"name":"scalar","y":["41601219663293903168500000000","2509635666627067312234367176161"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["4909059314900823410000000000","836545222209022437411455725387"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":72,"name":"D1 active volume tangent","y":["615120365385919024599800000000","2509635666627067312234367176161"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","0","0","0","0","1100000000","0","0","0","0","0","0"],"b":"-122827283"},{"i":132,"name":"joint1:1.5,1.5@start","y":["615120365385919024599800000000","2509635666627067312234367176161"],"a":["0","0","0","-470784270","0","405465106","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"127868495"}],"rhs":["-10260910348357232523952355427817314000","836545222209022437411455725387"],"left":[["2826622069652703598085758093670000000000","2509635666627067312234367176161"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["676632401924510927059780000000000000000","2509635666627067312234367176161"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["1276776952114034953135328885146000000000","2509635666627067312234367176161"]]}},{"i":1,"outer":{"b":[[1097279000,1099279000],[1070667000,1072667000]],"e":[50107000,52107000],"t":[210231000,212231000],"gamma":null},"cert":{"ok":true,"obj":0.010575468770651514,"support":[{"i":1,"name":"energy","y":["1426719900529077337036555042838","12440549596079669181913410573383"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"949893000"},{"i":12,"name":"common degree-","y":["545636421044598974419532076550","12440549596079669181913410573383"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1097279000"},{"i":14,"name":"odd energy degree","y":["545636421044598974419532076550","12440549596079669181913410573383"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["881083479484478362617022966288","12440549596079669181913410573383"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["881083479484478362617022966288","12440549596079669181913410573383"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2210231000"},{"i":21,"name":"even trace basic","y":["167723529219939694098745444869","12440549596079669181913410573383"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":27,"name":"alpha_0","y":["1292056566838262812616000000000","12440549596079669181913410573383"],"a":["-2000000000","0","0","0","0","-117647059","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-124764705"},{"i":28,"name":"V_0","y":["274703072287522209045500000000","12440549596079669181913410573383"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2121000000"},{"i":31,"name":"scalar","y":["199061801768295584555500000000","12440549596079669181913410573383"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["75641270519226624490000000000","12440549596079669181913410573383"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":72,"name":"D1 active volume tangent","y":["3075601826929595122999000000000","12440549596079669181913410573383"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","0","0","0","0","1100000000","0","0","0","0","0","0"],"b":"-101860855"},{"i":132,"name":"joint1:1.5,1.5@start","y":["3075601826929595122999000000000","12440549596079669181913410573383"],"a":["0","0","0","-463883162","0","405465106","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"115191195"}],"rhs":["-131564643743082147137277197033883644000","12440549596079669181913410573383"],"left":[["13882198313906271135854440474010000000000","12440549596079669181913410573383"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["3383162009622554635298900000000000000000","12440549596079669181913410573383"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["6343784438871979690742555042838000000000","12440549596079669181913410573383"]]}},{"i":2,"outer":{"b":[[1099000000,1101000000],[1049000000,1051000000]],"e":[39000000,41000000],"t":[279000000,281000000],"gamma":null},"cert":{"ok":true,"obj":0.009627125928252876,"support":[{"i":1,"name":"energy","y":["142036621561479061259996881","1244486295279937378511241522"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"961000000"},{"i":12,"name":"common degree-","y":["109398042370236302630695123","2488972590559874757022483044"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1099000000"},{"i":14,"name":"odd energy degree","y":["109398042370236302630695123","2488972590559874757022483044"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["174675200752721819889298639","2488972590559874757022483044"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["174675200752721819889298639","2488972590559874757022483044"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2279000000"},{"i":21,"name":"even trace basic","y":["5439763198540459771550293","414828765093312459503747174"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":28,"name":"V_0","y":["4550030801015001175000000","207414382546656229751873587"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2121000000"},{"i":29,"name":"alpha_1","y":["64434289997532477908300000","622243147639968689255620761"],"a":["-2000000000","0","0","0","0","-125000000","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-131000000"},{"i":31,"name":"scalar","y":["9858645114134792675000000","622243147639968689255620761"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["3791447288910210850000000","622243147639968689255620761"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":72,"name":"D1 active volume tangent","y":["154647047848158461375000000","622243147639968689255620761"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","0","0","0","0","1100000000","0","0","0","0","0","0"],"b":"-103745884"},{"i":132,"name":"joint1:1.5,1.5@start","y":["154647047848158461375000000","622243147639968689255620761"],"a":["0","0","0","-459228364","0","405465106","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"138628121"}],"rhs":["-1996804380107420470001554823000000","207414382546656229751873587"],"left":[["36349838997547376770789468750000000","32749639349472036276611619"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["170111752632974307512500000000000000","622243147639968689255620761"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["105799944477506825654432813500000000","207414382546656229751873587"]]}},{"i":3,"outer":{"b":[[1158253400,1160253400],[1142730700,1144730700]],"e":[53385000,55385000],"t":[208181000,210181000],"gamma":null},"cert":{"ok":true,"obj":0.015990919997494295,"support":[{"i":1,"name":"energy","y":["137477932232965629722114689","1027866660126037332685803850"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"946615000"},{"i":12,"name":"common degree-","y":["126397512827873133883195123","2055733320252074665371607700"],"a":["-1000000000","0","0","0","0","-1000000000","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1158253400"},{"i":14,"name":"odd energy degree","y":["126397512827873133883195123","2055733320252074665371607700"],"a":["0","0","-1000000000","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":17,"name":"To upper","y":["29711670327611625112206851","411146664050414933074321540"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":20,"name":"trace-","y":["29711670327611625112206851","411146664050414933074321540"],"a":["4000000000","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-2208181000"},{"i":21,"name":"even trace basic","y":["5540209702546247919459783","1027866660126037332685803850"],"a":["0","-1000000000","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"2000000000"},{"i":28,"name":"V_0","y":["502575058609853501000000","20557333202520746653716077"],"a":["-34000000000","0","0","0","0","-2000000000","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"-2121000000"},{"i":31,"name":"scalar","y":["327350896658445067000000","20557333202520746653716077"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":32,"name":"joint scalar","y":["175224161951408434000000","20557333202520746653716077"],"a":["0","-11180886641","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":72,"name":"D1 active volume tangent","y":["5596351478636088455000000","20557333202520746653716077"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","0","0","0","0","1100000000","0","0","0","0","0","0"],"b":"-168646736"},{"i":132,"name":"joint1:1.5,1.5@start","y":["5596351478636088455000000","20557333202520746653716077"],"a":["0","0","0","-491312716","0","405465106","0","0","0","0","0","0","0","2000000000","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"152159440"}],"rhs":["-328730670603344031564527878628532","20557333202520746653716077"],"left":[["31583745259057576160686119450000000","20557333202520746653716077"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["2623839296816236389932000000000000","20557333202520746653716077"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["6155986626499697300500000000000000","20557333202520746653716077"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["9351060240515108051442293780000000","20557333202520746653716077"]]}}];
function gcd2(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
function check(ok,what){if(!ok)throw Error(what)}
check(18n*S<200n*3n**25n,"log tail");let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;check(2n*S<fac,"exp tail");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");check(expP(S)[1]<EULER[0],"Euler upper");
let out=[];
for(let {i,outer,cert} of CERTS){
 check(outer.gamma===null,"no optional geometric filter");
 let d=buildOuter(outer),den=1n,lhs=names.map(()=>0n),rhs=0n;let supp=[];
 for(let row of cert.support){let p=BigInt(row.y[0]),q=BigInt(row.y[1]);check(q>0n&&p>=0n,"negative multiplier");den=den/gcd2(den,q)*q}
 for(let row of cert.support){let a=d.rows[row.i];check(a.name===row.name,"row name "+row.name);check(a.b===BigInt(row.b),"row rhs");
 check(a.a.length===row.a.length&&a.a.every((x,j)=>x===BigInt(row.a[j])),"coeff identity");
 let w=BigInt(row.y[0])*(den/BigInt(row.y[1]));for(let j=0;j<lhs.length;j++)lhs[j]+=w*a.a[j];rhs+=w*a.b;supp.push([row.i,row.name])}
 check(lhs.every(x=>x>=0n)&&rhs<0n,"strict dual");
 check(BigInt(cert.rhs[0])*den===rhs*BigInt(cert.rhs[1]),"rhs identity");
 for(let j=0;j<lhs.length;j++)check(BigInt(cert.left[j][0])*den===lhs[j]*BigInt(cert.left[j][1]),"lhs identity");
 let gg=gcd2(rhs,den*S);out.push({i,outer,nrows:cert.support.length,positiveLeft:lhs.filter(x=>x>0n).length,zeroLeft:lhs.filter(x=>x===0n).length,rhs:[String(rhs/gg),String(den*S/gg)],support:supp});
}
if(typeof console!=="undefined")console.log(JSON.stringify(out));else text(JSON.stringify(out));
