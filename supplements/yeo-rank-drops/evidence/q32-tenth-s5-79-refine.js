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
const lastRow=new Map(), recorded=new Set();let cellRows=[];const pck=new Map();
function packet(amax,vcap,c,J){
 let key=[amax,vcap,c,J].join(',');if(pck.has(key))return pck.get(key);
 function seek(n,lo,a,v,def){if(n===H)return true;
  let next=n+1,ub=2*(J-Math.max(0,c-next)),start=Math.max(lo,32-ub+def);
  for(let y=start;y<=Math.min(34,vcap-v);y++){let an=a+Math.min(2,y);if(an>amax)break;
   if(seek(next,y,an,v+y,def+Math.max(0,32-y)))return true;}
  return false;}
 const ok=seek(0,0,0,0,0);pck.set(key,ok);return ok;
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
  if(e0!==0n){const r=BigInt(r1),z=BigInt(cfg.s),u=BigInt(R)*e0;
   if(4n**BigInt(L)*(z*S)**z*(r*S)**r>(16n*z*S+u)**z*(BigInt(R)*S-u)**r)break;
  }
  // rigorous upper budget, scaled by 1e10 (lower bounds for F(16) and ln2)
  const U=10000000000n;
  const B=BigInt(w)*U-BigInt(cfg.s)*1323645n*100000n-4591n*BigInt(2*L)*693147n;
  const alphaCharge=108n*693147n*BigInt(al)*100n;
  const direct=B-928n*BigInt(R)*e0/100n;
  if(direct<alphaCharge)break;
  // Scale 10^12 for the independently certified five-linear auxiliary.
  const mid=BigInt(w)*1000000000000n-BigInt(cfg.s)*13144298219n*1000n-579930n*BigInt(2*L)*693147n;
  const charge=1208000n*693147n*BigInt(al)+92095n*BigInt(R)*e0/100n;
  if(mid<charge)break;
  const orbitB=B-909n*BigInt(R)*e0/1000n*10n;
  if(orbitB<alphaCharge)break;
  const vmax=mm?Number((2074n*BigInt(mm)*U+2000n*orbitB-116n*693147n*BigInt(al)*100000n)/(1000n*U)):0;
  let amax=Number(direct/(108n*693147n*100n));
  if(amax<2&&V>=2)break;
  if(amax===2&&al===2&&V>=3&&J<16*(H-1)+Math.max(0,c-(H-1)))break;
  const crossU=BigInt(R)*e0; const two=BigInt(w)*1000000000000n-BigInt(cfg.s)*12952150000000n-1360000n*BigInt(L)*693147n;
  if(two<1310000n*693147n*BigInt(al)+91256n*crossU/100n) break;
  const v3=Number((2074n*BigInt(mm)*1000000000000n+2000n*two-1620n*693147n*BigInt(al)*1000000n-1788240n*crossU)/(1000n*1000000000000n));
  const v2=Number((2074n*BigInt(mm)*1000000000000n+2000n*mid-1416n*693147n*BigInt(al)*1000000n-1805000n*crossU)/(1000n*1000000000000n));
  const UG=1000000000000n,Lfloor=693147n,XC=BigInt(R)*e0;
  let cap=Math.min(vmax,v2,v3);
  amax=Math.min(amax,Number((mid-92095n*XC/100n)/(1208000n*Lfloor)),Number((two-91256n*XC/100n)/(1310000n*Lfloor)));
  for(const [ak,ff,ck,dk,kD,kA] of [[562000,1314596943,730000,190000,912602,894164],[595000,1306320252,769000,175000,907842,892780],[582000,1310030872,742000,201000,910535,892160],[721000,1289762433,569000,29000,916831,898393]]){
   const BB=BigInt(w)*UG-BigInt(cfg.s*ff)*10000n-BigInt(ak*2*L)*Lfloor;
   amax=Math.min(amax,Number((BB-BigInt(kD)*XC/1000n)/(BigInt(2*ck)*Lfloor)));
   cap=Math.min(cap,Number((2074n*BigInt(mm)*UG+2000n*BB-BigInt(1160000+4*dk)*1000n*Lfloor*BigInt(al)-2n*BigInt(kA)*XC)/(1000n*UG)));
  }
  if(amax<al||cap<V)break;
  const vneed=Math.max(V,32*H+2*cfg.s-2*J-L);


  const gain=Math.max(L,32*H+2*cfg.s-2*J-cap);
  if(gain>L){L=gain;continue;}
  // At r1=R,L=2s, equality in Gram AMGM forces top s squares=16, all others=1.
  if(r1===R&&L>=2*cfg.s&&V>0)break;
  lastRow.set(key,[r1,r2,J,V,al,L,vneed,cap,amax,Number(e0)]);ok=true;break;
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

core=once(core,'for(let J=l;','cellRows=[]; let okay=false;for(let J=l;');core=once(core,'if(ok)return false;',`if(ok){ const row=lastRow.get([r1,r2,J,V,al,e[0]].join(',')); cellRows.push(JSON.stringify([...(row||[]),Number(e[1]),Number(t[0]),Number(t[1])])); okay=true;}`);
core=once(core,' return true;\n}\nfunction KL(',' return !okay;\n}\nfunction KL(');
const run=`
configure(cfg.R,cfg.H);precheck();
const hist=Array(10).fill(0);
let visits=0,splits=0,bad=[];
const boxes=require('fs').readFileSync(require('path').join(cfg.out,'bad'+cfg.R+'.json'),'utf8'); const inputs=JSON.parse(boxes).map(b=>b.map(x=>x.map(BigInt)));
for(const root of inputs) {
 const todo=[root];
 while(todo.length){
  const box=todo.pop();visits++;
  if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  if (U-L<100000n){for(const row of cellRows) recorded.add(row);bad.push(box.map(xs=>xs.map(String)));continue;}
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid;todo.push(left,right);splits++;
 }
}
require("fs").writeFileSync(require("path").join(cfg.out,"persistent-profiles.json"),JSON.stringify([...recorded].map(JSON.parse))); const roots=inputs.length,leaves=hist.reduce((x,y)=>x+y);
require('fs').writeFileSync(require('path').join(cfg.out,'persistent-open'+cfg.R+'.json'),JSON.stringify(bad));check(visits===roots+splits*2&&leaves+bad.length===roots+splits,'coverage');
console.log(JSON.stringify({s:cfg.s,H:cfg.H,R:cfg.R,roots,visits,splits,leaves,hist,pending:bad.length}));
`;
core=once(core,"Math.floor(7*R/10)+1","Math.floor(2*R/3)+1");core=once(core,"Math.floor(9*R/20)+1","Math.floor(2*R/5)+1");core=once(core,"rat(10,7),REQ1","rat(3,2),REQ1");core=once(core,"rat(20,9),REQ2","rat(5,2),REQ2");
const fn=new Function('require','cfg',core+'\n'+run);
fn(require,{s:5,H:5,R:Number(process.argv[4]),out:path.resolve(process.argv[3]||process.cwd())});
