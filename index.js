'use strict';
// Rank and unrank from row descriptors and the short paths between rows.
// No array of all words or of all representative points is used here.
const sum = v => v.reduce((a,b)=>a+b,0);
const mod = (i,n) => (i%n+n)%n;
const cmp = (a,b) => a<b ? -1 : a>b ? 1 : 0;

// Last index satisfying a monotone predicate. Indices are 0 through n-1.
function last(n,test) {
  let lo=-1, hi=n;
  while (hi-lo>1) {
    const j=Math.floor((hi+lo)/2);
    if (test(j)) lo=j;
    else hi=j;
  }
  return lo;
}

function lookup(a,k) {
  const j=last(a.length,i=>a[i][0]<=k);
  return j>=0 && a[j][0]===k ? a[j][1] : undefined;
}

// If single is true, shorten the first 'removed' bases by one level each,
// as in the proof. Otherwise use the examples' greedy shortening policy.
function compact({n,w,H,rows}, {links,removed,single=false}) {
  const r=w-2, m=rows.length, ell=Math.floor(n*(w-1)/w)+1;
  const stride=r+1;
  let remaining=removed, period=0;
  const blocks=[], byKey=[], direct=[];
  const rowKey=b=>[sum(b),...b.slice(2)].join(',');
  function atSite(b,t,i,x) {
    const y=b.map((v,j)=>v+(j===0?-t:j===1?t:0)+(j<i?1:0)+
                         (j===0 && i>r?1:0));
    return [...y,x];
  }
  function remember(v) { direct.push([v.join(','),period++]); }

  for (let q=0;q<m;++q) {
    const [b,d,z,hout]=rows[q], hin=rows[(q+m-1)%m][3];
    const initial=remaining;
    // Sum of the original bottom heights for t = 0,...,k-1.
    function bottomSum(k) {
      const v=b[r-1]+1;
      if (r!==2) return k*Math.max(ell,v);
      const c=Math.max(0,Math.min(k,ell-v+1)), a=k-c;
      return c*ell+a*(v+c)+a*(a-1)/2;
    }
    const cost=k=>Math.min(initial,single?k:k*(H-1)-bottomSum(k));
    const levels=k=>k*H-bottomSum(k)-cost(k);
    remaining-=cost(z+1);
    const start=period, upper=[];
    for (let x=hin;x>H+1;--x) for(let i=1;i<=stride;++i)
      upper.push(atSite(b,d,i,x));
    for (const v of upper) remember(v);
    const back=period;
    period+=d ? d*w-1 : stride;
    const main=period;
    period+=w*levels(z+1);
    const tail=period, extra=[];
    for (let x=H+1;x<=hout;++x) extra.push(atSite(b,z,0,x));
    for (const v of links[q]) extra.push(v);
    for (const v of extra) remember(v);
    const block={b,d,z,levels,start,upper,back,main,tail,extra};
    blocks.push(block);
    byKey.push([rowKey(b),block]);
  }
  if (remaining!==0 || (period/w)%n!==1 || !Number.isSafeInteger(period*n))
    throw Error('invalid plan or unsafe size');
  byKey.sort((a,b)=>cmp(a[0],b[0]));
  direct.sort((a,b)=>cmp(a[0],b[0]));

  function point(i) {
    const q=last(m,j=>blocks[j].start<=i);
    const {b,d,z,levels,start,upper,back,main,tail,extra}=blocks[q];
    if (i<back) return upper[i-start];
    if (i>=tail) return extra[i-tail];
    if (i<main) {
      const a=i-back, t=d-Math.floor(a/w), j=a%w;
      if (!d || j===0) return atSite(b,t,j+1,H+1);
      return atSite(b,t-1,Math.min(j+1,stride),H+(j===stride?2:1));
    }
    const a=i-main;
    const t=last(z+1,j=>w*levels(j)<=a);
    const j=a-w*levels(t), height=levels(t+1)-levels(t);
    const down=height*stride-1;
    return j<down ? atSite(b,t,1+j%stride,H-Math.floor(j/stride))
                  : atSite(b,t,0,H-height+j-down);
  }
  const origin=sum(point(0));
  const shift=(i,v)=>(i+origin-sum(v))/w;
  const size=n*period;
  function at(j) {
    if (!Number.isSafeInteger(j) || j<0 || j>=size) throw RangeError('rank');
    const i=j%period, v=point(i);
    const a=mod(Math.floor(j/period)+shift(i,v),n);
    return [a,...v.map(x=>(x+a)%n)].sort((x,y)=>x-y);
  }

  function locate(v) {
    const hit=lookup(direct,v.join(','));
    if (hit!==undefined) return hit;
    const x=v[r], y=v.slice(0,r), label=sum(y)%w;
    const base=y.map((a,j)=>a-(j<label?1:0)-(label>r && j===0?1:0));
    const row=lookup(byKey,rowKey(base));
    if (!row) return -1;
    const {b,z,d,levels,back,main}=row, t=base[1]-b[1];
    if (t<0 || t>z) return -1;
    if (x>H) {
      if (!d) return back+label-1;
      if (label===1) return back+(d-t)*w;
      return back+(d-t-1)*w+(x===H+2?stride:label-1);
    }
    const offset=main+w*levels(t), height=levels(t+1)-levels(t);
    if (label) return offset+(H-x)*stride+label-1;
    return offset+height*stride-1+x-H+height;
  }
  function rank(word) {
    if (!Array.isArray(word) || word.length!==w) return -1;
    let pos=0, score=Infinity, ties=0;
    for (let i=0;i<w;++i) {
      const x=word[i];
      if (!Number.isSafeInteger(x) || x<0 || x>=n || (i && x<=word[i-1])) return -1;
      const s=w*x-i*n;
      if (s<score) {pos=i; score=s; ties=1;}
      else if (s===score) ++ties;
    }
    if (ties!==1) return -1;
    const a=word[pos], v=[];
    for (let i=1;i<w;++i) v.push(mod(word[(i+pos)%w]-a,n));
    const j=locate(v);
    if (j<0 || j>=period || point(j).some((x,i)=>x!==v[i])) return -1;
    return j+period*mod(a-shift(j,v),n);
  }
  return {size,period,at,rank};
}
module.exports={compact};
