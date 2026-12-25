'use strict';
// Exact q32 reduction: no q33-specific primary group, orbit, or LP rows are imported.
const fs=require('fs'), path=require('path'), crypto=require('crypto');
const base=process.argv[2]||__dirname;
function source(file,digest){
  const s=fs.readFileSync(path.join(base,file),'utf8');
  if(crypto.createHash('sha256').update(s).digest('hex')!==digest)throw Error('unexpected '+file);
  return s;
}
const old=source('q32-k4-E62-certificate.js','7dbfc02c7e1d47f3de2a6baa88b4b96315b87ff6913fc980254602e7957c3015');
const newer=source('q33-entropy-box-enhanced.js','f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3');
function between(s,a,b){const p=s.indexOf(a),q=s.indexOf(b,p+1);if(p<0||q<0)throw Error('invalid pinned boundary');return s.slice(p,q);}
function once(s,a,b){if(s.split(a).length!==2)throw Error('unique match required');return s.replace(a,b);}
const entropy=once(between(newer,'function KL(','function test('),' ldEntropyExtra(lines,b1,b2,e,t,rawU1,rawU2,ucap);','');
const transfer=between(newer,'function test(',' const T=rat(Q1,32)')+
  between(newer,' if(fF(1,b1,e,t)<REQ1)return 4;','function solve(');
let core=old.slice(0,old.indexOf('function fU('))+
  between(newer,'function fU(','const Q=Q1')+
  between(old,'const RR=','function KL(')+entropy+transfer+
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=R===46?65:69'),
       'function configure(E,s,H0){\n E0int=E;s0=s;R=E-16*s;H=H0;','function configure(R0,H0){\n R=R0;H=H0;')+
  between(old,'function check(ok,msg)','function checkW28()');
const oldGroup=`  let V=Math.max(0,32*H-2*J,30*H-2*(J-l));
  let al=Math.max(0,Number(ce(BigInt(64*H-4*J),32n)),Number(ce(BigInt(60*H-4*(J-l)),30n)));`;
const newGroup=`  if(Lrel(r1,e[0])<2*(H-l))continue;
  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  for(let V=Math.max(D1,D2,32*H-2*J-Lrel(r1,e[0]));V<=4*(r1-J);V++){const al=Math.max(Math.min(2,V),2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
core=once(core,oldGroup,newGroup);
core=once(core,'  if(vu<0n)continue;',`  const mm=r1-J;
  // no nullity-dependent Gram bound
  if(mm===0&&(V||al||t[0]>0n||t[1]<0n))continue;
  if(mm){ const m=BigInt(mm);
   const cA=rootlb(mm,al),cV=rootlb(mm,V);
   vu=min(vu,A[1]-fl(m*cA,BigInt(R)));
   vu=min(vu,A[1]+16n*ce(m*S,BigInt(R))+8n*t[1]-fl(m*cV,BigInt(R)));
  }
  if(vu<0n)continue;`);
core+=`
// Second implementation: no logarithms in either Gram comparison.
const F3=10n**12n;
const exCache=new Map();
function expcap(y){if(exCache.has(y))return exCache.get(y); // exp(eta*R/16), y in 1e-9 units. 0 <= y*R/(16*S)<1.
 const p=y*BigInt(R),q=16n*S;check(0n<=p&&p<q,"small exponent");
 let term=F3,sm=F3;
 for(let j=1n;j<=20n;++j){term=ce(term*p,q*j);sm+=term;}
 const tail=ce(term*p*22n,21n*(22n*q-p)); const ans=sm+tail;
 exCache.set(y,ans);return ans;
}
function admiss(num,den,bits){const h=BigInt(bits);return h>=0n?num>=den*4n**h:num*4n**(-h)>=den}
const gtab=new Map();function Lrel(r,e0){
 const key=r+','+e0;if(gtab.has(key))return gtab.get(key);
 const n=expcap(e0)*(BigInt(R)*(S-e0))**BigInt(r),d=F3*(S*BigInt(r))**BigInt(r);
 let lo=-1024,hi=1024;check(admiss(n,d,lo)&&!admiss(n,d,hi),'glue endpoints');while(hi-lo>1){let mid=Math.floor((lo+hi)/2);if(admiss(n,d,mid))lo=mid;else hi=mid}
 gtab.set(key,lo);return lo;
}
const gramCache=new Map();
function gramOK(r1,r2,J,V,al,e0){
 let key=[r1,r2,J,V,al,e0].join(',');if(gramCache.has(key))return gramCache.get(key);
 const mm=r1-J,c=r1-r2,w=R+15*cfg.s-r1;
 // Each of the eight counted factors lifts at both modulo-four layers.
 let L=Math.max(0,20-2*c,10-c);
 const gnum=16n**BigInt(cfg.s)*BigInt(R)**BigInt(r1),gden=BigInt(r1)**BigInt(r1);
 // L is the actual nonnegative glue bit count; discard coordinate-axis height beyond 1.
 let ok=false;
 while(true){
  if(4n**BigInt(L)*gden>gnum)break;
  // rigorous upper budget, scaled by 1e10 (lower bounds for F(16) and ln2)
  const U=10000000000n;
  const B=BigInt(w)*U-BigInt(cfg.s)*1323645n*100000n-4591n*BigInt(2*L)*693147n;
  const alphaCharge=108n*693147n*BigInt(al)*100n;
  const direct=B-92n*BigInt(R)*e0/10n;
  if(direct<alphaCharge)break;
  // Scale 10^12 for the independently certified five-linear auxiliary.
  const mid=BigInt(w)*1000000000000n-BigInt(cfg.s)*13144298219n*1000n-579930n*BigInt(2*L)*693147n;
  const charge=1200000n*693147n*BigInt(al)+920n*BigInt(R)*e0;
  if(mid<charge)break;
  const orbitB=B-909n*BigInt(R)*e0/1000n*10n;
  if(orbitB<alphaCharge)break;
  const vmax=mm?Number((2074n*BigInt(mm)*U+2000n*orbitB-116n*693147n*BigInt(al)*100000n)/(1000n*U)):0;
  const amax=Number(direct/(108n*693147n*100n));
  if(amax<2&&V>=2)break;
  if(amax===2&&al===2&&V>=3&&J<16*(H-1)+Math.max(0,c-(H-1)))break;
  const v2=Number((2074n*BigInt(mm)*1000000000000n+2000n*mid-1400n*693147n*BigInt(al)*1000000n)/(1000n*1000000000000n));
  if(Math.min(vmax,v2)<V)break;
  const gain=Math.max(L,32*H+2*cfg.s-2*J-Math.min(vmax,v2));
  if(gain>L){L=gain;continue;}
  // At r1=R,L=2s, equality in Gram AMGM forces top s squares=16, all others=1.
  if(r1===R&&L>=2*cfg.s&&V>0)break;
  ok=true;break;
 }
 gramCache.set(key,ok);return ok;
}
const rc=new Map();function rootlb(m0,ex){
 const key=m0+','+ex;if(rc.has(key))return rc.get(key);
 const m=BigInt(m0),goal=(4n**BigInt(ex))*(S**m);let x=S,y=2n*S;
 while(y**m<=goal){x=y;y*=2n;}
 while(y-x>1n){const z=(x+y)/2n;if(z**m<=goal)x=z;else y=z;}
 rc.set(key,x);return x;
}
`;

core=once(core,'  if(ok)return false;','  if(ok&&splitOK(r1,r2,J,V,e,t,lo,ld,hi,hd))return false;}');
core+=`
function splitOK(r,r2,J,V,e,t,lo,ld,hi,hd){
 const m=r-J, need=Math.max(2*(H-r+r2),32*H-2*J-V);
 if(J===0||m===0)return need<=Lrel(r,e[0]);
 // x is a normalized nil Frobenius mass, measured wrt R; floors/ceilings outward.
 const j=BigInt(J),mm=BigInt(m),rb=BigInt(R),A=S-e[0];
 let x=j*A,y=BigInt(r)*S; // exact peak x/y
 if(x*ld<lo*y){x=lo;y=ld;}else if(x*hd>hi*y){x=hi;y=hd;}
 if(x<=0n||A*y<=S*x)return false;
 const n=expcap(e[1])*(rb*x)**j*(rb*(A*y-S*x))**mm;
 const d=F3*(j*y)**j*(mm*S*y)**mm;
 return admiss(n,d,need);
}
`;
const run=`
configure(cfg.R,cfg.H);precheck();
const b=rat(R===46?66:70,R),z=div(rat(1),b),rhs=sub(sub(mul(b,log(add(rat(4),sqrt(z)))),mul(b,log(b))),mul(LN2,sub(b,rat(1))));
check(rhs[1]<REQ1&&sub(sub(log(rat(5)),add(log(b),rat(1))),LN2)[1]<0n,"universal rank cutoff");
const hist=Array(10).fill(0);
let visits=0,splits=0,bad=[];
const seeds=JSON.parse(fs.readFileSync(path.join(cfg.out,'glue-open'+cfg.R+'.json'),'utf8')).map(b=>b.map(x=>x.map(BigInt))); for(const root of seeds) {
 const todo=[root];
 while(todo.length){
  const box=todo.pop();visits++;
  if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  if (U-L<100000n){bad.push(box.map(xs=>xs.map(String)));continue;}
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid;todo.push(left,right);splits++;
 }
}
const roots=seeds.length,leaves=hist.reduce((x,y)=>x+y);
require('fs').writeFileSync(require('path').join(cfg.out,'audit-split-open'+cfg.R+'.json'),JSON.stringify(bad));check(visits===roots+splits*2&&leaves+bad.length===roots+splits,'coverage');
console.log(JSON.stringify({s:cfg.s,H:cfg.H,R:cfg.R,roots,visits,splits,leaves,hist,pending:bad.length}));
`;
const fn=new Function('require','cfg','fs','path',core+'\n'+run);
fn(require,{s:7,H:3,R:Number(process.argv[4]),out:path.resolve(process.argv[3]||process.cwd())},fs,path);
