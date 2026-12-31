function run(p,f,lambda) {
 const m=f.length, q=p**m, mod=x=>((x%p)+p)%p, digs=x=>Array.from({length:m},(_,i)=>Math.floor(x/p**i)%p), enc=a=>a.reduce((s,x,i)=>s+mod(x)*p**i,0);
 const add=(a,b)=>enc(digs(a).map((v,i)=>v+digs(b)[i])), neg=a=>enc(digs(a).map(v=>-v)), sub=(a,b)=>add(a,neg(b));
 function mul(a,b){let t=Array(2*m-1).fill(0),x=digs(a),y=digs(b);for(let i=0;i<m;i++)for(let j=0;j<m;j++)t[i+j]+=x[i]*y[j];for(let i=2*m-2;i>=m;i--)for(let j=0;j<m;j++)t[i-m+j]-=t[i]*f[j];return enc(t.slice(0,m))}
 function inv(a){for(let b=1;b<q;b++)if(mul(a,b)===1)return b;throw Error('Not a field')}
 function ck(x){if(!x)throw Error('check failed')}
 for(let a=1;a<q;a++)inv(a);
 const S=new Set(), t=inv(sub(lambda,1)), v=1;
 for(let i=0;i<p;i++)for(let j=0;j<p;j++)S.add(add(i,mul(j,t)));
 const h=S.size,n=q*q,words=[],RR=new Map(),put=(w,a)=>{const k=w.join(',');ck(!RR.has(k));RR.set(k,[w,a])};
 function word(a,b){return [a,b,add(a,b),add(a,mul(lambda,b))]}
 for(let a=0;a<q;a++)for(let b=0;b<q;b++)words.push(word(a,b));
 for(let z of S){let a=mul(v,z),b=neg(mul(a,inv(lambda))),w=word(a,b),y=word(add(a,v),b);ck(w[3]===0 && y[3]===v);for(let n of [w,y]){put(n,-1);put([n[0],n[1],n[2],sub(v,n[3])],1)}}
 let ranks=[];
 for(let i=0;i<3;i++){const F=[i,3],G=[0,1,2].filter(j=>j!==i),key=(s,w)=>w[s[0]]*q+w[s[1]],maps=[F,G].map(s=>new Map(words.map((w,j)=>[key(s,w),j])));ck(maps.every(x=>x.size===n));let M=new Map(),D=new Set();for(let [w,x] of RR.values()){let l=maps[0].get(key(F,w)),r=maps[1].get(key(G,w));if(x===-1){ck(l===r);D.add(l)}else {ck(l!==r&&!M.has(l));M.set(l,r)}}ck(D.size===2*h && M.size===2*h);for(let l of D){let r=M.get(l);ck(D.has(r)&&M.get(r)===l&&r!==l)}ranks.push(n-D.size/2)}
 const C=mul(lambda,t), delta=sub(C,1), common=new Set();for(let z of S){let a=z,b=add(z,delta),pair=[a,b].sort((x,y)=>x-y).join();ck(!common.has(pair));common.add(pair)}
 return {p,q,lambda,h,energy:RR.size,ranks,no_4_cycle:true}
}
const cases=[[3,[0],2],[3,[1,0],3],[3,[1,2,0],3],[3,[2,1,0,0],3],[5,[1,1,0],5]];
for(const [p,f,l] of cases) console.log(JSON.stringify(run(p,f,l)));
