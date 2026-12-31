function pencilVerify(supports){
const W=Array.from({length:81},(_,i)=>[i/27|0,i/9%3|0,i/3%3|0,i%3]),T=W.map(([a,b,c,e],i)=>c===(a+b)%3&&e===(2*a+b)%3?i:-1).filter(i=>i>=0);
let total=0,pivs=new Set,verified=[],peak=0;
const subtract=(A,k,t)=>{const v=A[k]-t;if(!Number.isSafeInteger(v)||Math.abs(v)>32000)throw Error('overflow');peak=Math.max(peak,Math.abs(v));A[k]=v};
function tensorK(h,inds,sign){let D=[0,1,2,3].filter(i=>i!==h),M=new Int16Array(54*81);inds.forEach((t,loc)=>{const w=W[t];for(let i=0;i<3;i++)for(let b=0;b<3;b++){let out=D.map(k=>w[k]);out[i]=b;let c=27*i+9*b+3*w[D[i]]+w[h],v=sign>>loc&1?-1:1,row=(9*out[0]+3*out[1]+out[2])*2;for(let k=0;k<2;k++){let z=i===0?-1:i===k+1?1:0;M[(row+k)*81+c]+=v*z}}});return M}
for(const pattern of supports){
 let R=pattern.split(',').map(Number),h=[0,1,2,3].find(k=>new Set(R.map(t=>W[t][k])).size===2),atlas=tensorK(h,T,0);
 for(let sign=0;sign<64;sign++){
 let A=tensorK(h,R,sign),B=atlas.slice(),usedRows=new Set,usedCols=new Set;
 // Eliminate every unit pivot of K(R), applying the same integer basis operations to K(T).
 // Indexed columns/rows stay in place because only the unpivoted rectangle will be used.
 let rk=0;
 for(;;){let row=-1,col=-1;for(let i=0;i<54&&row<0;i++)if(!usedRows.has(i))for(let j=0;j<81;j++)if(!usedCols.has(j)&&Math.abs(A[81*i+j])===1){row=i;col=j;break}
 if(row<0)break;
 const pivot=A[81*row+col];for(let i=0;i<54;i++)if(!usedRows.has(i)&&i!==row&&A[81*i+col]){let f=A[81*i+col]*pivot;for(let j=0;j<81;j++)if(!usedCols.has(j)){subtract(A,81*i+j,f*A[81*row+j]);subtract(B,81*i+j,f*B[81*row+j])}}
 for(let j=0;j<81;j++)if(!usedCols.has(j)&&j!==col&&A[81*row+j]){let f=A[81*row+j]*pivot;for(let i=0;i<54;i++)if(!usedRows.has(i)){subtract(A,81*i+j,f*A[81*i+col]);subtract(B,81*i+j,f*B[81*i+col])}}
 usedRows.add(row);usedCols.add(col);rk++}
 let unit=false,max=0;for(let i=0;i<54;i++)if(!usedRows.has(i))for(let j=0;j<81;j++)if(!usedCols.has(j)){if(A[81*i+j])throw Error('non-unit pivot remaining');max=Math.max(max,Math.abs(B[81*i+j]));if(Math.abs(B[81*i+j])===1)unit=true}
 if(rk!==48||!unit)throw Error('rank or tangent');pivs.add(max);total++;
 }verified.push(pattern)}
return {total,patterns:verified.length,peak,rk:48,unitTangent:true,maximumTangentAbsValues:[...pivs]}}

const cases=["4,17,33,37,56,66","8,22,28,51,57,74","5,15,19,34,38,48","6,23,39,52,58,71","1,14,43,47,62,76","7,11,21,59,69,73","2,25,31,44,64,77","3,16,35,49,68,78","8,9,28,41,57,70","17,18,37,50,66,79","14,24,30,47,62,63","6,10,29,52,71,72","16,20,35,36,55,78","2,12,44,45,60,77","4,18,33,50,56,79","9,22,41,51,70,74","10,23,29,39,58,72","1,24,30,43,63,76","12,25,31,45,60,64","3,20,36,49,55,68","7,11,21,27,40,53","34,38,48,54,67,80","5,15,19,54,67,80","27,40,53,59,69,73"];
console.log(pencilVerify(cases));
