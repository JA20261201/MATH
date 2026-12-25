'use strict';
// Ternary-ratio interval bisection and explicit integer-power Gram check, independent of primary log implementation.
// node universal-H3-R47-audit.js PATH_TO_PINNED_EVIDENCE EMPTY_OUTPUT_DIRECTORY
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
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=70'),
       'function configure(E,s,H0){\n E0int=E;s0=s;R=E-16*s;H=H0;','function configure(R0,H0){\n R=R0;H=H0;')+
  between(old,'function check(ok,msg)','function checkW28()');
const oldGroup=`  let V=Math.max(0,32*H-2*J,30*H-2*(J-l));
  let al=Math.max(0,Number(ce(BigInt(64*H-4*J),32n)),Number(ce(BigInt(60*H-4*(J-l)),30n)));`;
const newGroup=`  const D1=Math.max(0,32*H-2*J+2*Math.max(0,l-H)),D2=Math.max(0,30*H-2*(J-l));
  const c0=r1-r2,m0=r1-J;
  const aa=ellLimit(r1,e[0]);if(aa<2*(3-c0))continue;
  const va=Math.max(D1,D2,96-2*J-aa),vb=pass===1?va:4*m0;
  for(let V=vb;V>=va;--V){const al=Math.max(Math.min(V,2),2*Math.floor(D1/32)+Math.min(2,D1%32),2*Math.floor(D2/30)+Math.min(2,D2%30));`;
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
core=once(core,'  if(ok)return false;','  if(ok&&(pass===1||gnorm(r1,r2,J,V,e,lo,ld,hi,hd)))return false;}');
core+=`
const ememo=new Map();
function ellLimit(r,elo){ // univariate cap decreases with e on the full current rank range
 const key=[r,elo].join('/'); if(ememo.has(key))return ememo.get(key);
 const n=BigInt(r),u=BigInt(R)*elo, K=16n*256n*S, // exp(u/(16S)) <= (1-u/(16*256*S))^-256
       num=K**256n*(BigInt(R)*(S-elo))**n, den=(K-u)**256n*(n*S)**n;
 // exact threshold 4^ell<=num/den, including negative ell.
 let ell=0, a=num,b=den;
 if(a>=b){while(4n*b<=a){ell++;b*=4n;}}
 else {while(a<b){ell--;a*=4n;}}
 ememo.set(key,ell);return ell;
}
function gnorm(r,r2,J,V,e,lo,ld,hi,hd){
 const m=r-J,required=Math.max(2*(3-r+r2),96-2*J-V);
 if(m===0||J===0)return ellLimit(r,e[0])>=required;
 // S times the normalized nil budget and S times total X energy/R.
 const total=S-e[0],low=max(0n,fl(S*lo,ld)),high=min(total,ce(S*hi,hd));
 if(high<low)return false;
 const N=BigInt(r),j=BigInt(J),M=BigInt(m),RR=BigInt(R),K=4096n*S, U=RR*e[1];
 // True optimum in [low,high] is the nearest point to total*j/r.
 // Use independent ceilings on both sides when the optimum is interior.
 const left=max(N*low,min(N*high,total*j));
 const aa=RR*left, bb=RR*(N*total-left);
 let num=(K**256n)*(aa**j)*(bb**M),
     den=((K-U)**256n)*((N*S*j)**j)*((N*S*M)**M);
 if(required>=0) den*=4n**BigInt(required);else num*=4n**BigInt(-required);
 return num>=den;
}
`;
const run=`
const rtest=cas;configure(rtest,3);precheck();
const b=rat(3,2),one=rat(1),z=div(one,b),cl=log(b);
const phi=sub(mul(b,sub(log(add(rat(4),sqrt(z))),cl)),mul(sub(b,one),LN2));
const deriv=sub(sub(log(rat(5)),add(cl,one)),LN2);
check(phi[1]<REQ1&&deriv[1]<0n,'independent universal rank cap');
const hist=Array(10).fill(0);
let visits=0,splits=0,leaves=0,roots=0,pending=0,leftover=[];
const arr=pass===1?ROOT_BOXES:JSON.parse(require('fs').readFileSync(require('path').join(out,'U47-ind-pass1.json'),'utf8')).map(b=>b.map(x=>x.map(BigInt)));
for(const root of arr){
  roots++; let stack=[root],rootLeaves=0,rootSplits=0;
  while(stack.length){
    const box=stack.pop();visits++;
    if(!clamp(box)){hist[0]++;leaves++;rootLeaves++;continue}
    const k=test(box); if(k>=0){hist[k]++;leaves++;rootLeaves++;continue}
    const L=box[2][0],U=box[2][1],mid=(2n*L+U)/3n;
    if(U-L<=(pass===1?500000n:10000n)){pending++;rootLeaves++;leftover.push(box.map(p=>p.map(String)));continue}
    const left=box.map(([x,y])=>[x,y]), right=box.map(([x,y])=>[x,y]);
    left[2][1]=mid;right[2][0]=mid;
    stack.push(left,right);splits++;rootSplits++;
  }
  check(rootLeaves===rootSplits+1,'per-root conservation');
}


check(leaves+pending===roots+splits && visits===roots+2*splits,'whole-domain conservation');

require('fs').writeFileSync(require('path').join(out,'U47-ind-pass'+pass+'.json'),JSON.stringify(leftover));
if(pass===2)check(!pending,'final cover open');
console.log(JSON.stringify({q:32,s:'unrestricted',H:3,R:47,pass,roots,visits,splits,leaves,hist,pending}));
`;
const out=path.resolve(process.argv[3]||process.cwd());
for(const pass of [1,2])new Function('cas','pass','require','out',core+'\n'+run)(47,pass,require,out);
