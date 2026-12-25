'use strict';
// Independent E127 fifth-nullity finite cover. Reuses the pinned transfer/entropy engine,
// but enumerates exact integer glue lengths and checks fresh scale-10^12 Gram
// budgets. No q33-specific primary group, orbit, or LP rows are imported.
// Usage: node s5-independent.js [path/to/evidence]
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
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=R+10'),
       'function configure(E,s,H0){\n E0int=E;s0=s;R=E-16*s;H=H0;','function configure(R0,H0){\n R=R0;H=H0;')+
  between(old,'function check(ok,msg)','function checkW28()');
const oldGroup=`  let V=Math.max(0,32*H-2*J,30*H-2*(J-l));
  let al=Math.max(0,Number(ce(BigInt(64*H-4*J),32n)),Number(ce(BigInt(60*H-4*(J-l)),30n)));`;
const newGroup=`  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  const V=Math.max(D1,D2),al=Math.max(2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
core=once(core,oldGroup,newGroup);
core=once(core,'  if(vu<0n)continue;',`  const mm=r1-J;
  if(!auditGram(r1,r2,J,V,al,e[0]))continue;
  if(mm===0&&(V||al||t[0]>0n||t[1]<0n))continue;
  if(mm){ const m=BigInt(mm);
   const cA=rootlb(mm,al),cV=rootlb(mm,V);
   vu=min(vu,A[1]-fl(m*cA,BigInt(R)));
   vu=min(vu,A[1]+16n*ce(m*S,BigInt(R))+8n*t[1]-fl(m*cV,BigInt(R)));
  }
  if(vu<0n)continue;`);
core+=`
// All rounded quantities below have a common denominator 10^12.
function auditGram(r1,r2,J,Vlb,alb,etaGridLo){
 const K=1000000000000n,floorLn2=693147000000n,F16under=13236450000000n;
 const a=BigInt(alb),mm=BigInt(r1-J),r=BigInt(r1),c=r1-r2;
 const w=BigInt(R+90)-r, upperG=16n**6n*BigInt(R)**r, denomG=r**r;
 if(4n**61n*denomG<=upperG)throw Error('L upper domain insufficient');
 for(let ell=0;ell<=60;ell++){
  if(ell<10-c||ell<20-2*c)continue;
  const l=BigInt(ell);
  if(4n**l*denomG>upperG)continue;
  const reserve=K*w-6n*F16under-2n*l*4591n*floorLn2/10000n;
  // Cross term: .92 * 47 * eta (etaGridLo is scaled by 10^9)
  const cross=92n*BigInt(R)*etaGridLo*10n;
  const spare=K*w-6n*12952150000000n-136n*l*floorLn2/100n;
  if(spare<128n*a*floorLn2/100n+91n*BigInt(R)*etaGridLo*10n)continue;
  if(reserve<108n*a*floorLn2/100n+cross)continue;
  const angularCross=909n*BigInt(R)*etaGridLo; // No conditional angular-charge shortcut.
  const orbit=2074n*mm*K + 2000n*(reserve-angularCross)-1160n*a*floorLn2;
  const Vmin=BigInt(Math.max(0,Vlb,140-2*J-ell));
  // No cyclic shortcut.
  if(mm===0n&&Vmin>0n)continue;
  if(r1===R && ell>=12 && Vmin>0n)continue;
  if(1000n*Vmin*K>orbit)continue;
  const mid=K*w-6n*13144298219000n-2n*l*579930n*floorLn2/1000000n;
  const eta=BigInt(R)*etaGridLo*1000n;
  if(mid<120n*a*floorLn2/100n+92n*eta/100n)continue;
  if(Vmin>K)throw Error('val');
  const alphaHi=(reserve-92n*eta/100n)*100n/(108n*floorLn2);
  if(alphaHi<2n&&Vmin>=2n)continue;
  if(alphaHi===2n&&Vmin>=3n&&J<48+Math.max(0,c-3))continue;
  const xt=BigInt(R)*etaGridLo; const sb=BigInt(6); const ek=BigInt(ell);
  if(4n**ek*(sb*S)**sb*(r*S)**r>(16n*sb*S+xt)**sb*(BigInt(R)*S-xt)**r)continue;
  let skip=false;
  for(const [af,fv,cf,df,k1,k2] of [[680000,1295215000,655000,115000,912560,894120],[579930,1314429821,604000,64000,920950,902500],[562000,1314596943,730000,190000,912602,894164],[595000,1306320252,769000,175000,907842,892780],[582000,1310030872,742000,201000,910535,892160],[721000,1289762433,569000,29000,916831,898393]]){
   const B=K*w-sb*BigInt(fv)*10000n-2n*ek*BigInt(af)*693147n;
   if(1000000n*B<2n*BigInt(cf)*a*floorLn2+BigInt(k1)*eta){skip=true;break}
   if(1000n*Vmin*K>2074n*mm*K+2000n*B-BigInt(1160000+4*df)*a*693147000n-2n*BigInt(k2)*xt){skip=true;break}
  }
  if(skip)continue;
  const v5=2074n*mm*K+2000n*mid-1400n*a*floorLn2-1804n*eta;
  const v2=2074n*mm*K+2000n*spare-1240n*a*floorLn2-1800n*eta;
  if(1000n*Vmin*K>v5 || 1000n*Vmin*K>v2)continue;
  return true;
 }
 return false;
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
const rtest=R0;configure(rtest,4);precheck();
const hist=Array(10).fill(0);
let pending=0,visits=0,splits=0,leaves=0,roots=0;
for(const root of ROOT_BOXES){
  roots++; let stack=[root],rootLeaves=0,rootSplits=0;
  while(stack.length){
    const box=stack.pop();visits++;
    if(!clamp(box)){hist[0]++;leaves++;rootLeaves++;continue}
    const k=test(box); if(k>=0){hist[k]++;leaves++;rootLeaves++;continue}
    const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
    if(U-L<=500000n){pending++;rootLeaves++;leaves++;continue;}
    const left=box.map(([x,y])=>[x,y]), right=box.map(([x,y])=>[x,y]);
    left[2][1]=mid;right[2][0]=mid;
    stack.push(left,right);splits++;rootSplits++;
  }
  check(rootLeaves===rootSplits+1,'per-root conservation');
}


check(leaves===roots+splits && visits===roots+2*splits,'whole-domain conservation');

console.log(JSON.stringify({q:32,E:R0+96,g:6,H:4,R:R0,scaleGram:12,roots,visits,splits,leaves,hist,pending}));
`;
for(const R of [Number(process.argv[3])])new Function('R0',core+'\n'+run)(R);
