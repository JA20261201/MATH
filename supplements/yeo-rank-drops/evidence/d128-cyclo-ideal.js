// Exact integer proof of the angular envelope. No floating point or dependencies.
// For ln upper bounds use units 10^-8. For y in [1,2), t=(y-1)/(y+1): 2t+2t^3/[3(1-t^2)] is an upper bound.
// 0.69 < ln(2) < 0.70 follows from the same positive series at t=1/3.
const S=100000000n,ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b, ab=a=>a<0n?-a:a, mx=(a,b)=>a>b?a:b,mn=(a,b)=>a<b?a:b;
function up(n,d){if(n<=0n)throw RangeError();let k=0n;while(n>=2n*d){d*=2n;k++}while(n<d){n*=2n;k--}let t=n-d,h=n+d;return k*(k<0n?69000000n:70000000n)+ceil(2n*t*S,h)+ceil(2n*t**3n*S,3n*h*(h*h-t*t))}
let worst=-S,at='',n=0;
for(let l=93n;l<107n;l++){let h=l+1n,M=mx(ab(h-100n),ab(l-100n)),m=mx(0n,mx(l-100n,100n-h)),D=mx(ab(l*l-10000n),ab(h*h-10000n));for(let a=-100n;a<100n;a++){let b=a+1n,u=mn(l*a,h*a),v=mx(l*b,h*b),z=mx(ab(4n*u-(10000n+h*h)),ab(4n*v-(10000n+l*l)));let A=M*M+2n*h*(100n-a),B=z*z+3n*D*D;
let val=v*10000n+ceil(29n*up(A,10000n)+17n*up(B,400000000n),80n)-600n*m*m*10000n-3125n*l*l;
if(val>worst){worst=val;at=l+','+a}n++}}
if(n!==2800||worst!==-100502n||at!=='100,83')throw Error('certificate mismatch');
console.log('d=128; gamma=5/16; boxes='+n+'; max_upper_times_1e8='+worst+'; worst_lower_endpoints_times_100='+at+'; PASS');
