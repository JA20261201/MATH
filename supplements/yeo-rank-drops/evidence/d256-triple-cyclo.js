// Exact integer proof of the angular envelope. No floating point or dependencies.
// For ln upper bounds use units 10^-8. For y in [1,2), t=(y-1)/(y+1): 2t+2t^3/[3(1-t^2)] is an upper bound.
// 0.69 < ln(2) < 0.70 follows from the same positive series at t=1/3.
const S=100000000n,ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b, ab=a=>a<0n?-a:a, mx=(a,b)=>a>b?a:b,mn=(a,b)=>a<b?a:b;
function up(n,d){if(n<=0n)throw RangeError();let k=0n;while(n>=2n*d){d*=2n;k++}while(n<d){n*=2n;k--}let t=n-d,h=n+d;return k*(k<0n?69000000n:70000000n)+ceil(2n*t*S,h)+ceil(2n*t**3n*S,3n*h*(h*h-t*t))}

// d=256. Test γ=47/200 and radial penalty 1400. r and t endpoints scaled by K.
const K=500n; let worst=-10000000000n,at='',num=0;
for(let l=470n;l<530n;l++){let h=l+1n,M=mx(ab(h-K),ab(l-K)),m=mx(0n,mx(l-K,K-h)),D=mx(ab(l*l-K*K),ab(h*h-K*K));for(let a=-K;a<K;a++){let b=a+1n,u=mn(l*a,h*a),v=mx(l*b,h*b),z=mx(ab(4n*u-(K*K+h*h)),ab(4n*v-(K*K+l*l)));
let A=M*M+2n*h*(K-a),B=z*z+3n*D*D,lo=mx(0n,mx(a,-b)),hi=mx(ab(a),ab(b)),C=mx(ab(4n*lo*lo-2n*b*K-K*K),ab(4n*hi*hi-2n*a*K-K*K))+12n*M*K;
let val=ceil(v*S,K*K)+ceil(58n*up(A,K*K)+45n*up(B,4n*K**4n)+18n*up(C*C,K**4n),200n)+ceil(-1400n*m*m*S,K*K)+ceil(-47n*l*l*S,200n*K*K);
if(val>worst){worst=val;at=l+','+a}num++}}
if(num!==60000||worst!==-499574n||at!=='501,460')throw Error('certificate mismatch');
console.log('d=256; gamma=47/200; 60000 boxes; max_upper_times_1e8=-499574; PASS');
