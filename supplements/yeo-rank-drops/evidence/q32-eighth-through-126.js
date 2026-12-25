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
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=R+(cfg.s===4?7:8)'),
       'function configure(E,s,H0){\n E0int=E;s0=s;R=E-16*s;H=H0;','function configure(R0,H0){\n R=R0;H=H0;')+
  between(old,'function check(ok,msg)','function checkW28()');
const oldGroup=`  let V=Math.max(0,32*H-2*J,30*H-2*(J-l));
  let al=Math.max(0,Number(ce(BigInt(64*H-4*J),32n)),Number(ce(BigInt(60*H-4*(J-l)),30n)));`;
const newGroup=`  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  const V=Math.max(D1,D2),al=Math.max(2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
core=once(core,oldGroup,newGroup);
core=once(core,'  if(vu<0n)continue;',`  const mm=r1-J;
  if(!gramOK(r1,r2,J,V,al,e[0]))continue;
  if(mm===0&&(V||al||t[0]>0n||t[1]<0n))continue;
  if(mm){ const m=BigInt(mm);
   const cA=rootlb(mm,al),cV=rootlb(mm,V);
   vu=min(vu,A[1]-fl(m*cA,BigInt(R)));
   vu=min(vu,A[1]+16n*ce(m*S,BigInt(R))+8n*t[1]-fl(m*cV,BigInt(R)));
  }
  if(vu<0n)continue;`);
core+=`
const gramCache=new Map();
function gramOK(r1,r2,J,V,al,e0){
 let key=[r1,r2,J,V,al,e0].join(',');if(gramCache.has(key))return gramCache.get(key);
 const mm=r1-J,c=r1-r2,w=R+15*cfg.s-r1;
 // Each of the eight counted factors lifts at both modulo-four layers.
 let L=Math.max(0,16-2*c,8-c);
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
  const orbitB=B<=25000000000n?B-69n*BigInt(R)*e0/10n:B;
  if(orbitB<alphaCharge)break;
  const vmax=mm?Number((2074n*BigInt(mm)*U+2000n*orbitB-116n*693147n*BigInt(al)*100000n)/(1000n*U)):0;
  const amax=Number(direct/(108n*693147n*100n));
  if(amax<2&&V>=2)break;
  if(amax===2&&al===2&&V>=3&&J<16*(H-1)+Math.max(0,c-(H-1)))break;
  if(vmax<V)break;
  const gain=Math.max(L,32*H+2*cfg.s-2*J-vmax);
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

const run=`
configure(cfg.R,cfg.H);precheck();
const hist=Array(10).fill(0);
let visits=0,splits=0;
for(const root of ROOT_BOXES) {
 const todo=[root];
 while(todo.length){
  const box=todo.pop();visits++;
  if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  check(mid>L && mid<U,'unclosed one-unit eta cell');
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid;todo.push(left,right);splits++;
 }
}
const roots=ROOT_BOXES.length,leaves=hist.reduce((x,y)=>x+y);
check(visits===roots+splits*2&&leaves===roots+splits,'coverage');
check(roots===cfg.roots&&splits===cfg.splits&&visits===cfg.visits&&
 JSON.stringify(hist)===JSON.stringify(cfg.hist),'expected case receipt');
console.log(JSON.stringify({s:cfg.s,H:cfg.H,R:cfg.R,roots,visits,splits,leaves,hist,pending:0}));
`;
const fn=new Function('require','cfg',core+'\n'+run);
for(const c of [
 {s:4,H:4,R:61,roots:75177,visits:75177,splits:0,hist:[0,50549,2865,5659,350,499,0,0,15255,0]},
 {s:4,H:4,R:62,roots:78817,visits:79673,splits:428,hist:[0,47813,3417,6714,342,470,0,0,20489,0]},
 {s:5,H:3,R:46,roots:40003,visits:40681,splits:339,hist:[0,26411,1508,3293,162,276,0,0,8692,0]}
])fn(require,c);
