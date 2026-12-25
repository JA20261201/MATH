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
const core=old.slice(0,old.indexOf('function fU('))+
  between(newer,'function fU(','const Q=Q1')+
  between(old,'const RR=','function KL(')+entropy+transfer+
  once(once(between(old,'let ROOT_BOXES','function solve('),'let rmax=E-(s===2?29:41)-s','let rmax=45'),
       'function configure(E,s,H0){\n E0int=E;s0=s;R=E-16*s;H=H0;','function configure(R0,H0){\n R=R0;H=H0;')+
  between(old,'function check(ok,msg)','function checkW28()');
const run=`
function exceptional(){
 let den=1000000n, maxNum=0n,maxDen=1n,arg=0;
 for(let i=1;i<=154;i++){let r=BigInt(i);
  let b=isqrt(31n*den*den/r)+1n;
  check(b*b*r>31n*den*den,'square-root upper');
  let n=(4n*den+b)**(2n*r)*31n**r,d=den**(2n*r)*r**r;
  if(i===1){n*=31n;}else{n*=16n*15n**(r-1n);d*=(r-1n)**(r-1n);}
  check(n < (1n<<120n)*d,'defective square <2^120');
  if(n*maxDen>maxNum*d){maxNum=n;maxDen=d;arg=i;}
 }
 check(arg===36,'max defective case');return arg;
}
const top=exceptional();configure(31,2);precheck();
const b=rat(73,50),z=div(rat(1),b),c=rat(1);
const rhs=sub(sub(mul(b,log(add(rat(4),sqrt(z)))),mul(mul(c,b),log(b))),mul(LN2,sub(b,rat(1))));
const derivative=sub(sub(log(rat(5)),mul(c,add(log(b),rat(1)))),LN2);
check(rhs[1]<REQ1&&derivative[1]<0n,"universal upper rank cutoff");

const hist=Array(10).fill(0);
let count=0,splits=0;for(const root of ROOT_BOXES){
 let stack=[root];while(stack.length){
  const box=stack.pop();count++;if(!clamp(box)){hist[0]++;continue}
  const k=test(box);if(k>=0){hist[k]++;continue}
  const L=box[2][0],U=box[2][1],mid=(L+U)/2n;
  check(mid>L&&mid<U&&count<1000000,'unresolved interval');
  const left=box.map(([x,y])=>[x,y]),right=box.map(([x,y])=>[x,y]);
  left[2][1]=mid;right[2][0]=mid; stack.push(left,right);splits++;
 }
}
const roots=ROOT_BOXES.length,leaves=hist.reduce((x,y)=>x+y);

check(roots===26962&&count===30832&&splits===1935&&leaves===28897,'exact counts');
check(JSON.stringify(hist)==='[0,21366,590,2046,50,122,0,0,4723,0]','exact reasons');
check(count===roots+2*splits&&leaves===roots+splits,'cover conservation');

console.log(JSON.stringify({q:32,actualNullity:"unrestricted",H:2,R:31,defectiveRanks:154,largestDefectiveCapRank:top,roots,count,splits,leaves,hist,pending:0}));
`;
new Function(core+'\n'+run)();
