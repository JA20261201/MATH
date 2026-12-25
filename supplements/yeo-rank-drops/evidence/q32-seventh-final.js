'use strict';
// Fixed q32 E=111, H=3, a=s=4. Pinned q32 predicates; independent Gram and packet refinements.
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
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=R+6'),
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
 const mm=r1-J,c=r1-r2,w=107-r1;
 // all three counted finite factors contribute to the first and second excess layers
 let L=Math.max(0,14-2*c,7-c);
 const gnum=65536n*47n**BigInt(r1),gden=BigInt(r1)**BigInt(r1);
 if(4n**21n*gden<=gnum)throw Error("unproved L ceiling");
 // L is the actual nonnegative glue bit count; discard coordinate-axis height beyond 1.
 let ok=false;
 while(L<=20){
  if(4n**BigInt(L)*gden>gnum)break;
  // rigorous upper budget, scaled by 1e10 (lower bounds for F(16) and ln2)
  const U=10000000000n;
  const B=BigInt(w)*U-4n*1323645n*100000n-4591n*BigInt(2*L)*693147n;
  const direct=B-92n*47n*e0/10n;
  if(direct<0n||108n*693147n*BigInt(al)*100n>direct)break;
  const vmax=mm?Number((2074n*BigInt(mm)*U+2000n*B-116n*693147n*BigInt(al)*100000n)/(1000n*U)):0;
  if(vmax<V)break;
  const gain=Math.max(L,104-2*J-vmax);
  if(gain>L){L=gain;continue;}
  // Exact Gram equality when r1=47 and L >=8 implies U=0, residual operator norm <=1, odd residual constant and V=0.
  if(r1===47&&L>=8&&V>0)break;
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
const rtest=47;configure(rtest,3);precheck();
const hist=Array(10).fill(0);
let count=0,splits=0; for(const root of ROOT_BOXES){
 let stack=[root];while(stack.length){
  const box=stack.pop();count++;if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  check(mid>L&&mid<U&&count<1000000,"unresolved interval");
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid; stack.push(left,right);splits++;
 }
}
const roots=ROOT_BOXES.length,leaves=hist.reduce((x,y)=>x+y);

check(roots===36274&&count===38250&&splits===988&&leaves===37262,'expected counts');
check(JSON.stringify(hist)==='[0,20741,1223,3421,142,168,0,0,11567,0]','expected reasons');
check(count===roots+2*splits&&leaves===roots+splits,'cover conservation');
console.log(JSON.stringify({q:32,E:111,s:4,a:4,H:3,R:47,roots,count,splits,leaves,hist,pending:0}));
`;
new Function(core+'\n'+run)();
