'use strict';
// Three sequential covers, centered glue and split-volume; no free nullity parameter.
// node universal-H3-R47.js PATH_TO_PINNED_EVIDENCE EMPTY_OUTPUT_DIRECTORY
// Exact q32 reduction: no q33-specific primary group, orbit, or LP rows are imported.
const fs=require('fs'), path=require('path'), crypto=require('crypto');
const base=process.argv[2]||__dirname;
const out = path.resolve(process.argv[3]||process.cwd());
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
const newGroup=`  const ellMax=cfg.stage>=2?Lrel(r1,e[0]):100000;
  if(ellMax<2*(H-l))continue;
  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  const firstV=Math.max(D1,D2,32*H-2*J-ellMax);
  for(let V=firstV;V<=(cfg.stage<3?firstV:4*(r1-J));V++){const al=Math.max(cfg.stage>=2?Math.min(2,V):0,2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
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
const gtab=new Map();
function Lrel(r,e0){
 let key=r+','+e0;if(gtab.has(key))return gtab.get(key);
 const u=sc(point(e0),R), m=div(sub(rat(R),u),rat(r));
 const f=add(sc(u,1,16),sc(log(m),r));
 const v=Number(fl(div(f,sc(LN2,2))[1],S));gtab.set(key,v);return v;
}
const rc=new Map();function rootlb(m0,ex){
 const key=m0+','+ex;if(rc.has(key))return rc.get(key);
 const m=BigInt(m0),goal=(4n**BigInt(ex))*(S**m);let x=S,y=2n*S;
 while(y**m<=goal){x=y;y*=2n;}
 while(y-x>1n){const z=(x+y)/2n;if(z**m<=goal)x=z;else y=z;}
 rc.set(key,x);return x;
}
`;

core=once(core,'  if(ok)return false;','  if(ok&&(cfg.stage<3||splitOK(r1,r2,J,V,e,t,lo,ld,hi,hd)))return false;}');
core+=`
function splitOK(r,r2,J,V,e,t,lo,ld,hi,hd){
 const m=r-J, need=Math.max(2*(H-r+r2),32*H-2*J-V);
 if(J===0||m===0)return need<=Lrel(r,e[0]);
 // x is a normalized nil Frobenius mass, measured wrt R; floors/ceilings outward.
 const A=S-e[0],xmin=fl(lo*S,ld),xmax=ce(hi*S,hd),at=BigInt(J)*A/BigInt(r);
 if(xmin>A||xmax<0n)return false;
 const xv=xmax<at?[xmax,xmax]:(xmin>at+1n?[xmin,xmin]:[at,at+1n]);
 const Rb=BigInt(R),j=BigInt(J),mb=BigInt(m);
 const xa=ce(Rb*xv[1],j),xb=ce(Rb*(A-xv[0]),mb);if(xa<=0n||xb<=0n)return false;
 const score=sc(add(add(sc(log(point(xa)),J),sc(log(point(xb)),m)),sc(e,R,16)),1);
 // u may be as high as e[1] (and use e[0] for available X energy): always outward.
 return score[1]>=sc(LN2,2*need)[0];
}
`;
const run=`
configure(cfg.R,cfg.H);precheck();
const b=rat(R===46?66:70,R),z=div(rat(1),b),rhs=sub(sub(mul(b,log(add(rat(4),sqrt(z)))),mul(b,log(b))),mul(LN2,sub(b,rat(1))));
check(rhs[1]<REQ1&&sub(sub(log(rat(5)),add(log(b),rat(1))),LN2)[1]<0n,"universal rank cutoff");
const hist=Array(10).fill(0);
let visits=0,splits=0,bad=[];
const seeds=cfg.stage===1?ROOT_BOXES:JSON.parse(fs.readFileSync(path.join(cfg.out,'U47-stage'+(cfg.stage-1)+'.json'),'utf8')).map(b=>b.map(x=>x.map(BigInt))); for(const root of seeds) {
 const todo=[root];
 while(todo.length){
  const box=todo.pop();visits++;
  if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  if (U-L<(cfg.stage===1?1000000n:100000n)){bad.push(box.map(xs=>xs.map(String)));continue;}
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid;todo.push(left,right);splits++;
 }
}
const roots=seeds.length,leaves=hist.reduce((x,y)=>x+y);
require('fs').writeFileSync(require('path').join(cfg.out,'U47-stage'+cfg.stage+'.json'),JSON.stringify(bad));check(visits===roots+splits*2&&leaves+bad.length===roots+splits,'coverage');
if(cfg.stage===3)check(!bad.length,'open final interval');console.log(JSON.stringify({nullity:"unrestricted",q:32,H:cfg.H,R:cfg.R,stage:cfg.stage,roots,visits,splits,leaves,hist,pending:bad.length}));
`;
const fn=new Function('require','cfg','fs','path',core+'\n'+run);
for(const stage of [1,2,3]) fn(require,{H:3,R:47,out,stage},fs,path);
