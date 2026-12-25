'use strict';
// Independent integer domain and per-root conservation audit; same two hash-pinned underlying transfer bounds.
// Run: node universal-H3-R46-audit.js path/to/evidence.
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
const newGroup=`  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  const V=Math.max(D1,D2),al=Math.max(2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
core=once(core,oldGroup,newGroup);
core=once(core,'  if(vu<0n)continue;',`  const mm=r1-J;
  // No Gram, no glue, no dependence on s.
  if(mm===0&&(V||al||t[0]>0n||t[1]<0n))continue;
  if(mm){ const m=BigInt(mm);
   const cA=rootlb(mm,al),cV=rootlb(mm,V);
   vu=min(vu,A[1]-fl(m*cA,BigInt(R)));
   vu=min(vu,A[1]+16n*ce(m*S,BigInt(R))+8n*t[1]-fl(m*cV,BigInt(R)));
  }
  if(vu<0n)continue;`);
core+=`
const rc=new Map();function rootlb(m0,ex){
 const key=m0+','+ex;if(rc.has(key))return rc.get(key);
 const m=BigInt(m0),goal=(4n**BigInt(ex))*(S**m);let x=S,y=2n*S;
 while(y**m<=goal){x=y;y*=2n;}
 while(y-x>1n){const z=(x+y)/2n;if(z**m<=goal)x=z;else y=z;}
 rc.set(key,x);return x;
}
`;
const run=`
const rtest=cas;configure(rtest,3);precheck();
const b=rat(R===46?66:70,R),one=rat(1),z=div(one,b),cl=log(b);
const phi=sub(mul(b,sub(log(add(rat(4),sqrt(z))),cl)),mul(sub(b,one),LN2));
const deriv=sub(sub(log(rat(5)),add(cl,one)),LN2);
check(phi[1]<REQ1&&deriv[1]<0n,'independent universal rank cap');
const hist=Array(10).fill(0);
let visits=0,splits=0,leaves=0,roots=0,pending=0,leftover=[];
for(const root of ROOT_BOXES){
  roots++; let stack=[root],rootLeaves=0,rootSplits=0;
  while(stack.length){
    const box=stack.pop();visits++;
    if(!clamp(box)){hist[0]++;leaves++;rootLeaves++;continue}
    const k=test(box); if(k>=0){hist[k]++;leaves++;rootLeaves++;continue}
    const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
    if(U-L<=500000n){pending++;rootLeaves++;leftover.push(box.map(p=>p.map(String)));continue}
    const left=box.map(([x,y])=>[x,y]), right=box.map(([x,y])=>[x,y]);
    left[2][1]=mid;right[2][0]=mid;
    stack.push(left,right);splits++;rootSplits++;
  }
  check(rootLeaves===rootSplits+1,'per-root conservation');
}


check(leaves+pending===roots+splits && visits===roots+2*splits,'whole-domain conservation');

check(!pending,'unresolved eta region');console.log(JSON.stringify({q:32,s:"unrestricted",H:3,R:rtest,roots,visits,splits,leaves,hist,pending}));
`;
for(const rtest of [46]) {if(rtest!==46&&rtest!==47) throw Error('expected 46 or 47'); new Function('cas',core+'\n'+run)(rtest);}
