const CASES=[[110,2,5],[111,2,5],[111,3,4],[111,4,3]];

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
let REQ1,REQ2,R,H,s0,E0int; const EULER=rat(2719,1000);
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


const RR=rat(133,200),CC=rat(2077,1000),AL=rat(69,50);
function lpCheck(lines,b1,b2,e,t){
 const A=sub(rat(1),e),r1=Number(ce(b1[0]*BigInt(R),S)),r2=Number(ce(b2[0]*BigInt(R),S));
 // Each rank interval came from exactly one integer r; clamp cannot change this integer.
 if(!Number.isInteger(r1)||!Number.isInteger(r2)||r1<r2)throw Error("rank metadata");
 let l=r1-r2;
 for(let J=l;J<=(l===0?0:r1);J++){
  let V=Math.max(0,34*H-2*J,32*H-2*(J-l));
  let al=Math.max(0,Number(ce(BigInt(68*H-4*J),34n)),Number(ce(BigInt(64*H-4*(J-l)),32n)));
  // c0 x' >= (V + 2 alpha al)/R
  let xl=div(sc(add(rat(V),sc(AL,2*al)),1,R),CC)[0];
  let m=rat(r1-J,R),a=rat(al,R),q0=mul(a,LN2);
  // Common rank, energy, trace, effective strengthened trace, correlated joint scalar.
  let vu=min(sub(A,point(xl))[1],sub(sub(A,t),sc(point(xl),1,2))[1]);
  vu=min(vu,sub(sub(A,m),sc(q0,2))[1]);
  vu=min(vu,div(sub(sub(sub(sub(mul(add(rat(1),RR),A),mul(RR,m)),q0),t),mul(RR,point(xl))),add(rat(1),RR))[1]);
  let jointc=mul(LN2,sc(add(rat(V),sc(rat(4909,1000),2*al)),1,R));
  vu=min(vu,add(A,sc(sub(sub(sub(sc(point(xl),-9,4),jointc),sc(t,5)),sc(m,5)),1,10))[1]);
  if(vu<0n)continue;
  // Integer J/R must satisfy every independent affine entropy upper bound.
  let lo=0n,ld=S,hi=vu,hd=S,jlo=rat(J,R)[0],ok=true;
  for(let [aa,bb] of lines){
    let c=jlo-bb;
    if(aa===0n){if(c>0n){ok=false;break}}
    else if(aa>0n){if(c*ld>lo*aa){lo=c;ld=aa}}
    else{let n=-c,d=-aa;if(n*hd<hi*d){hi=n;hd=d}}
    if(lo*hd>hi*ld){ok=false;break}
  }
  if(ok)return false;
 }
 return true;
}
function KL(p,u){let op=sub(rat(1),p),ou=sub(rat(1),u);if(p[0]<=0n||op[0]<=0n||u[0]<=0n||ou[0]<=0n)return [0n,100n*S];return add(mul(p,log(div(p,u))),mul(op,log(div(op,ou))));}
function uUpper(b1,b2,U1){
 let pmax=min(S,ce(b2[1]*S,b1[0]));if(pmax===S)return S;
 let del=max(0n,U1-REQ1),cap=min(S,pmax+sqrt(div(point(del),b1))[1]);
 if(cap===pmax)return cap;
 let lo=pmax,hi=cap;let bp=sc(div(point(del),b1),2)[1];
 for(let i=0;i<8;i++){
  let m=fl(lo+hi,2n);if(m<=pmax||m>=S)break;
  if(KL(point(pmax),point(m))[0]>bp)hi=m;else lo=m;
 }
 return hi;
}
function makeLine(slope,off){return [slope[1],off[1]]}
// log-tangent parameters chosen rationally. All logs and exponentials are exact enclosures.
let tang=[];
for(let ii of [2,3,4,5])for(let vv of [3,4,5]){
 let mu=rat(ii,4),u0=rat(vv,10),a=sub(expP(mu[0]),rat(1)),D=add(rat(1),mul(a,u0));
 tang.push({mu,a,D,logD:log(D)});
}
let joint=[];
for(let ii of [2,3,4])for(let jj of [1,2])for(let vv of [3,4,5]){
 let mu=rat(ii,4),lambda=rat(jj,2),a=sub(expP(mu[0]),rat(1)),B=mul(expP(mu[0]),sub(expP(lambda[0]),rat(1))),u0=rat(vv,10);
 joint.push({mu,lambda,a,B,u0});
}
function entropyLines(b1,b2,e,U1,U2,umin,ucap){
 let A=sub(rat(1),e),k=div(b1,A),l=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],delta=point(max(0n,U1-REQ1)),U0=sqrt(mul(b1,delta));
 let lines=[makeLine(k,U0),[0n,b1[1]]];
 let uc=point(ucap),D2=add(point(U2-REQ2),mul(b2,log(uc)))[1];
 if(D2<0n)return {impossible:true};
 let den=mul(A,uc),k2=div(b2,den),off2=add(l,sqrt(mul(b2,point(D2))));
 let V1=[makeLine(k2,off2)],Vmix=[];lines.push(V1[0]);
 // Both quotient-chain factors pay nil entropy. Independent upper line.
 lines.push(makeLine(k2,add(l,sqrt(mul(b2,sc(point(D2),1,2))))));
 for(let t of tang){
  let {mu,a,D,logD}=t,sl=div(a,mul(mu,D)),c0=add(sub(logD,rat(1)),div(rat(1),D));
  lines.push(makeLine(mul(k,sl),div(add(sc(delta,2),mul(b1,c0)),mu)));
  let ll=makeLine(mul(k2,sl),add(l,div(add(point(2n*D2),mul(b2,c0)),mu)));lines.push(ll);V1.push(ll);
  let lm=makeLine(sc(mul(k2,sl),1,2),add(l,div(add(point(D2),mul(b2,c0)),mu)));
  Vmix.push(lm);lines.push([2n*lm[0],lm[1]]);
 }
 // Joint first entropy. Tangent at a feasible anchor based on approximate cumulative energy .3-.5.
 for(let t of joint){
  let {mu,lambda,a,B,u0}=t,D=add(add(rat(1),mul(a,u0)),mul(B,sub(rat(1),point(umin)))),logD=log(D);
  let c0=add(sub(logD,rat(1)),div(add(rat(1),mul(B,sub(rat(1),point(umin)))),D));
  lines.push(makeLine(div(mul(k,a),mul(mu,D)),div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,c0)),mu)));
 }
 let preliminary=lines.slice();
 function more(){
  // v1 lower (j0−B2)/K2; use a small deterministic selection of valid upper slopes and offsets.
  for(let [K2,B2] of [V1[0],V1[2],V1[5],V1[8],V1[11]])for(let t of joint){
   if(K2<=0n)continue;
   let {mu,lambda,a,B,u0}=t;
   // tangent anchor uses v/A=u0, (v−v1)/A=.05, any positive anchor is valid.
   let D=add(add(rat(1),mul(a,u0)),sc(B,1,20)),dA=mul(D,A);
   let cB=div(B,mul(point(K2),dA)),M=add(mu,mul(b1,cB));
   let C0=add(sub(log(D),rat(1)),add(div(rat(1),D),mul(cB,point(B2))));
   let sl=div(mul(k,add(a,B)),mul(D,M));
   let of=div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,C0)),M);
   lines.push(makeLine(sl,of));
  }

  // Mixed quotient pair gives j0<=B2+K2(v+v1), hence v1>=(j0−B2)/K2−v.
  for(let [K2,B2] of [Vmix[1],Vmix[4],Vmix[7],Vmix[10]])for(let t of joint){
   if(K2<=0n)continue;
   let {mu,lambda,a,B,u0}=t;
   let D=add(add(rat(1),mul(a,u0)),sc(B,1,20)),dA=mul(D,A);
   let cB=div(B,mul(point(K2),dA)),M=add(mu,mul(b1,cB));
   let C0=add(sub(log(D),rat(1)),add(div(rat(1),D),mul(cB,point(B2))));
   let sl=div(mul(k,add(a,sc(B,2))),mul(D,M));
   let of=div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,C0)),M);
   lines.push(makeLine(sl,of));
  }
  return lines;
 }
 return {preliminary,more};
}

function test(box){
 let [b1,b2,e,t]=box;if(b2[0]>b1[1])return 0;
 let U1=fU(1,b1,e,t),U2=fU(2,b2,e,t);
 if(U1<REQ1)return 1;
 if(U2<REQ2)return 2;
 let umin=expP(fl((REQ2-U2)*S,b2[0]))[0],pmax=min(S,ce(b2[1]*S,b1[0]));
 umin=min(umin,S-1n); // conservative
 if(umin>pmax&&pmax>0n){
  let p=point(pmax),u=point(umin),onep=sub(rat(1),p),oneu=sub(rat(1),u);
  let kl=add(mul(p,log(div(p,u))),mul(onep,log(div(onep,oneu))))[0];kl=max(0n,kl);
  let loss=fl(b1[0]*kl,2n*S);if(U1-loss<REQ1)return 3;
 }


 if(fF(1,b1,e,t)<REQ1)return 4;

 if(fF(2,b2,e,t)<REQ2)return 5;
 let ucap=uUpper(b1,b2,U1);if(ucap<umin)return 7;
 let L=entropyLines(b1,b2,e,U1,U2,umin,ucap);
 if(L.impossible)return 7;
 if(lpCheck(L.preliminary,b1,b2,e,t))return 8;
 if(lpCheck(L.more(),b1,b2,e,t))return 9;
 return -1;
}
function clamp(box){let [b1,b2,e,t]=box;b1[0]=max(b1[0],b2[0]);b2[1]=min(b2[1],b1[1]);if(b1[0]>b1[1]||b2[0]>b2[1])return false;
 let maxT=sqrt(mul(sub(rat(1),point(e[0])),point(b2[1])))[1];t[0]=max(t[0],-maxT);t[1]=min(t[1],maxT);return box.every(x=>x[0]<=x[1]);
}


let ROOT_BOXES=[];
function configure(E,s,H0){
 E0int=E;s0=s;R=E-16*s;H=H0;
 REQ1=rat(34*H*6931,R*10000)[0];REQ2=rat(32*H*6931,R*10000)[0];
 let rmax=s===2?R+1:s===3?66:53,rmin=s===2?R+1:s===3?65:53,mmax=Number(isqrt(BigInt(R*rmax)));
 ROOT_BOXES=[];
 for(let r1=rmin;r1<=rmax;r1++)for(let r2=Math.floor(R/2)+1;r2<=r1;r2++)for(let m=-mmax;m<=mmax;m++){
  if(m*m>R*r2)continue;
  ROOT_BOXES.push([rat(r1,R),rat(r2,R),[0n,rat(1,5)[1]],rat(m,R)]);
 }
}
function solve(limit=2000000){let q=ROOT_BOXES.map(b=>b.map(x=>[...x])),count=0,hist=Array(10).fill(0),w=[1n,1n,2n,1n],steps=0;while(q.length&&count<limit){let box=q.pop();count++;if(count%10000===0)console.log('PROGRESS '+JSON.stringify({R,countBefore:count-1,hist,left:q.length+1,steps}));if(!clamp(box)){hist[0]++;continue}let t=test(box);if(t>=0){hist[t]++;continue}let widths=box.map((x,i)=>(x[1]-x[0])*w[i]);let aa=widths.reduce((x,y)=>x>y?x:y),ia=widths.indexOf(aa);if(widths[ia]<1000n)return {fail:box.map(x=>x.map(String)),count,hist};let m=fl(box[ia][0]+box[ia][1],2n),l=box.map(x=>[...x]),r=box.map(x=>[...x]);l[ia][1]=m;r[ia][0]=m;q.push(l,r);steps++;}return{count,hist,left:q.length,steps,cache:lncache.size,pending:q.map(b=>b.map(x=>x.map(String)))}}


function check(ok,msg){if(!ok)throw Error("coarse certificate: "+msg)}
check(18n*S < 200n*3n**25n,"log tail");
let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;
check(2n*S<fac,"exp tail");
check(897n* (2n*35n*50n+8n*69n) *6931n >1439n*35n*50n*10000n,"normalized spectral c upper");
check(891n*(2n*33n*50n+8n*69n)*6931n >1439n*33n*50n*10000n,"j2 normalized spectral coefficient upper");
check(441n*1284n*25n>94n*500n*275n,"exceptional Delta2>.9");
check(9n*1000n*250n*133n>10n*891n*3n*200n,"exceptional Delta2>C2p/r");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<rat(2719,1000)[0],"Euler upper");

check(CC[0]*LN2[0]>1439n*S*S/1000n,"c0 spectral upper");
check((mul(CC,sub(rat(4),sc(div(rat(12,1000),RR),2)))[0])>rat(94,25)[1],"exception spectral adjustment");
function precheck(){
 for(let [j,zhi,req] of [[1,rat(5,4),REQ1],[2,rat(2),REQ2]]){
  const c=rat(j+1,2),alpha=sub(log(rat(5)),rat(1,10));
  let env=add(rat(1,10),div(add(alpha,mul(c,log(zhi))),zhi));
  let der=sub(sub(c,alpha),mul(c,log(zhi)));
  check(env[1]<req&&der[1]<0n,"rank domain "+j);
 }
 const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(4)),rat(1,10)),2,3),rat(1))[1]),3,2));
 check(etaBound[1]<REQ2,"eta cutoff");

}

function checkLocalSurplusAndOrbits(){
 const a0=add(div(rat(1),sc(LN2,4)),rat(1,4)),c0=sub(a0,rat(1,2));
 const g16=sub(sub(rat(15),mul(a0,log(rat(16)))),mul(c0,log(rat(15))));
 check(sub(sub(rat(40),sc(g16,3)),mul(a0,sc(LN2,2)))[1]<rat(14,100)[0],"W40 budget");
 check(sub(sub(rat(53),sc(g16,4)),mul(a0,sc(LN2,2)))[1]<rat(13,100)[0],"W53 budget");
 check(sub(sub(rat(1),sc(a0,1,16)),sc(c0,1,15))[0]>rat(95,100)[1],"G derivative");
 check(c0[0]>rat(11,100)[1]&&div(c0,sub(rat(1),a0))[1]<rat(1,3)[0]&&log(rat(3))[0]>S,"G(x>1)>.22");
 check(515n**11n*1515n**3n < 1100n**11n*100n**3n,"W40 deficit");
 check(715n**15n*1515n**4n < 1500n**15n*100n**4n,"W53 deficit");
 const B=1000000n;
 for(let [a,w,r,expected] of [[2,28,81,23592],[3,41,67,34523],[4,54,53,34827]]){
  let maxv=0n,def=15*a-w;
  for(let m=1;m<r;m++){
   let lo=B,hi=16n*B+1n,goal=16n*B**BigInt(m);
   while(hi-lo>1n){let md=(lo+hi)>>1n;if(md**BigInt(m)<=goal)lo=md;else hi=md}
   check(lo**BigInt(m)<=goal&&goal<(lo+1n)**BigInt(m),"root bracket");
   let c=BigInt(r-def)*B-BigInt(m)*lo;if(c<=0n)continue;
   let den=(BigInt(r-m)*B)**BigInt(r-m),num=16n**BigInt(a+1)*c**BigInt(r-m);
   check(num<49n*den,"high orbit");
   let v=(1000n*num+den-1n)/den;if(v>maxv)maxv=v;
  }
  check(maxv===BigInt(expected),"table max");
 }
 for(let[a,r,R]of[[2,81,79],[2,80,78],[3,67,63],[4,53,47]])
  check(16n**BigInt(a)*BigInt(R)**BigInt(r)<256n*BigInt(r)**BigInt(r),"global Gram bound");
}
checkLocalSurplusAndOrbits();
const EXPECTED=[{"E":110,"s":2,"rootCount":5420,"count":12140,"steps":3360,"hist":[0,3029,810,1906,142,74,0,0,2819,0]},{"E":111,"s":2,"rootCount":5613,"count":15657,"steps":5022,"hist":[0,3110,836,2349,142,78,0,0,4120,0]},{"E":111,"s":3,"rootCount":7597,"count":22829,"steps":7616,"hist":[0,4067,1373,3615,172,125,0,0,5861,0]},{"E":111,"s":4,"rootCount":2530,"count":9118,"steps":3294,"hist":[0,877,777,1840,57,43,0,0,2211,19]}];
for(const [E,s,H0] of CASES){
 configure(E,s,H0);precheck();
 let result=solve(100000);
 let summary={E,s,R,H,rootCount:ROOT_BOXES.length,...result};delete summary.pending;
 if(result.left===0&&!result.fail){if(result.count!==2*result.steps+ROOT_BOXES.length||result.hist.reduce((a,b)=>a+b,0)!==result.steps+ROOT_BOXES.length)throw Error(JSON.stringify(summary));summary.pass=true;}
 let exp=EXPECTED.find(x=>x.E===E&&x.s===s);
 check(summary.pass&&summary.rootCount===exp.rootCount&&summary.count===exp.count&&summary.steps===exp.steps&&JSON.stringify(summary.hist)===JSON.stringify(exp.hist),"expected exact forest counts");console.log(JSON.stringify(summary));
}
