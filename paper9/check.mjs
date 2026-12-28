// Paper IX. Node.js, no dependencies. All large counter estimates use BigInt.
// An array of columns. A zero-height matrix still has its original width.
import assert from 'node:assert/strict'
import { winner } from './winner.mjs'

const seed = h => [Array(h).fill(0), Array(h).fill(1)]
const trim = A => {
  let h = A[0]?.length ?? 0
  while (h && A.every(c => c[h-1] === 0)) h--
  return A.map(c => c.slice(0,h))
}
const key = JSON.stringify

// Hunter, Definition 1.1. Walk the previous row's parent chain.
function expand(A,k) {
  assert(Number.isSafeInteger(k) && k >= 0)
  if (!A.length) return []
  const j = A.length-1, C = A[j], parents = []
  for (let m=0; m<C.length; ++m) {
    const row = []
    for (let i=0; i<=j; ++i) {
      const prev = p => m ? parents[m-1][p] : p-1
      let p = prev(i)
      while (p >= 0 && A[p][m] >= A[i][m]) p = prev(p)
      row.push(p)
    }
    if (row[j] < 0) break
    parents.push(row)
  }
  const r = parents.length-1, out = A.slice(0,j)
  if (r < 0 || !k) return trim(out)
  const root = parents[r][j]
  const delta = A.slice(root,j).map((c,b) => c.map((_,m) => {
    if (m >= r) return 0
    let i = root+b
    while (i > root) i = parents[m][i]
    return i === root ? C[m]-A[root][m] : 0
  }))
  for (let t=1;t<=k;t++)
    for (let i=root;i<j;i++)
      out.push(A[i].map((v,m) => v+t*delta[i-root][m]))
  return trim(out)
}

// A second implementation constructs the complete strict ancestor sets,
// scans all candidates and copies one cell at a time.
function bySets(A,k) {
  if (!A.length) return []
  const j = A.length-1, C = A[j]
  const ancestors = []
  let root = -1, r = -1
  for (let m=0;m<C.length;m++) {
    const row = []
    for (let i=0;i<=j;i++) {
      let p = -1
      for (let t=0;t<i;t++)
        if (A[t][m] < A[i][m] && (!m || ancestors[m-1][i].has(t))) p = t
      row.push(p < 0 ? new Set() : new Set([...row[p],p]))
      if (i===j && p>=0) { root=p; r=m }
    }
    ancestors.push(row)
  }
  const out = A.slice(0,j)
  if (root >= 0)
    for (let t=1;t<=k;t++)
      for (let i=root;i<j;i++) {
        const c = [...A[i]]
        for (let m=0;m<r;m++)
          if (i===root || ancestors[m][i].has(root)) c[m] += t*(C[m]-A[root][m])
        out.push(c)
      }
  return trim(out)
}

function lex(A,B) {
  for (let i=0;i<Math.min(A.length,B.length);i++)
    for (let m=0;m<Math.max(A[i].length,B[i].length);m++) {
      const d = (A[i][m]??0)-(B[i][m]??0)
      if (d) return Math.sign(d)
    }
  return Math.sign(A.length-B.length)
}
const prefix = (A,B) => A.length<=B.length && lex(A,B.slice(0,A.length))===0
const stairs = (r,n) => Array.from({length:n+1},(_,i)=>Array(r).fill(i))
const states = new Map()
for (let h=1;h<=5;h++) states.set(key(seed(h)),seed(h))
let transitions=0, hits=0
for (const A of states.values()) {
  if (A[0]?.length) {
    const pair = trim(A.slice(0,2))
    assert(pair[0].length>0)
    assert.deepEqual(pair,seed(pair[0].length))
  }
  let prev = []
  for (let k=0;k<=4;k++) {
    const B=expand(A,k)
    assert.deepEqual(B,bySets(A,k))
    if (A.length) assert(lex(B,A)<0)
    assert(prefix(prev,B))
    assert(prefix(A.slice(0,-1),B))
    assert(B.length+1>=A.length)
    if (B.length<=6 && Math.max(0,...B.flat())<=12) states.set(key(B),B)
    prev=B
    transitions++
    // Test the no-overshoot inequality on short descendants of this child.
    for (let cut=0;cut<=B.length;cut++) {
      const M=trim(B.slice(0,cut))
      assert(lex(M,expand(A,Math.max(1,cut-1)))<=0)
      hits++
    }
  }
  if (states.size>20000) throw Error('unexpectedly large test family')
}

for (let r=1;r<=6;r++) for (let x=1;x<=20;x++) {
  let A = expand(seed(r+1),x+1)
  assert.deepEqual(A,stairs(r,x+1))
  A=expand(A,x+2)
  assert.equal(A.length,2*x+3)
  assert(A.slice(1).every(c=>c[0]>0))
  assert(prefix(seed(r),A))
}
function trace(A,x,steps) {
  const list=[]
  for (let i=0;i<steps && A.length;i++) {
    A=expand(A,++x)
    list.push([x,A])
  }
  return list
}
const early = trace(seed(2),1,3)
assert.deepEqual(early,[
  [2,[[0],[1],[2]]],
  [3,[[0],[1],[1],[1],[1]]],
  [4,Array.from({length:5},()=>[[0],[1],[1],[1]]).flat()]
])
assert.equal(early[2][1].filter(c=>c[0]>0).length,15)
for (let x=0;x<=16;x++) {
  const run=trace(seed(1),x,x+3)
  assert.deepEqual(run.at(-1),[2*x+3,[]])
}
assert.deepEqual(trace(seed(2),0,6).at(-1),[5,[]])
assert.deepEqual(trace([[0],[1],[2]],0,2).at(-1),[2,[[0],[1],[0],[1],[0],[1]]])

console.log({states:states.size,transitions,hits})
// These checks enumerate budget shapes, not the enormous evaluations.
// For each shape use the largest input allowed even if its matrix is invalid.
function audit(radix) {
  let cases=0
  const dec = radix===10
  const base=BigInt(radix), unit=dec?2:1, tail=dec?2:1, stride=2*unit
  const seedCost = h => stride*h+2+tail
  const pow = e => base**BigInt(e)
  for (let n=seedCost(dec?3:2)+1;n<=128;n++) {
    const h=Math.floor((n-2-tail-1)/stride)
    const e=n-seedCost(h)
    const t=[pow(e)-1n]
    // Lower bounds on the counter when each successive shorter seed is met.
    for (let j=1;j<h;j++) {
      const x=t[j-1]
      // Truncate the exponent downwards to keep the check small.
      t.push((x+2n)*2n**(x>20n?41n:2n*x+1n))
    }
    const direct = pow(n-tail)-1n
    assert(2n*t.at(-1)+3n>direct || (h===2 && 4n*2n**15n>direct))
    for (let s=1;s<=h;s++)
      for (let w=2;w*(unit*s+1)+tail<n;w++) {
        const y=pow(n-w*(unit*s+1)-tail)-1n
        if (w===2) assert(y<=t[h-s])
        else {
          assert(s<h)
          const allowance=t[h-s-1]
          assert(y<=allowance && BigInt(w)<=allowance+2n)
        }
        cases++
      }
  }
  for (let n=4;n<=128;n++) {
    const maxHeight=pow(n-tail-1)-1n
    const bound=BigInt(stride)*maxHeight+BigInt(3+tail)
    for (let i=1;i<n-tail;i++) {
      const length=BigInt(stride)*(pow(i)-1n)+BigInt(2+n-i)
      assert(length<=bound)
    }
    assert.equal(bound,dec?4n*10n**BigInt(n-3)+1n:2n**BigInt(n-1)+2n)
  }
  console.log({radix,cases})
}
audit(2)
audit(10)

// Decimal boundaries. Directly verify the first few expansions, without
// evaluating either of the two enormous outputs.
const dozen = trace([[0],[1],[2]],9,2)
const thirteen = trace(seed(2),9,3)
assert.deepEqual(dozen[0],[10,[[0],...Array(11).fill([1])]])
assert.deepEqual(dozen[1],[11,Array.from({length:12},()=>[[0],...Array(10).fill([1])]).flat()])
assert.deepEqual(thirteen[1],[11,[...stairs(1,8),...Array(12).fill([9])]])
assert.deepEqual(thirteen[2],[12,[...stairs(1,7),...Array.from({length:13},()=>[[8],...Array(11).fill([9])]).flat()]])
assert(11n*2n**120n > 10n**10n && 12n*2n**144n > 10n**14n)
for(let d=1;d<=4;d++){
  const x=10n**BigInt(d)-1n
  assert((x+1n)*2n**(x-1n)>10n**BigInt(d+1))
}
console.log('Short decimal traces OK')

for (const base of [2,10]) {
  for (let n=0;n<=128;n++) for (const macro of [false,true]) {
    const result=winner(n,base,macro)
    if (n<(base===10?3:2)) assert.equal(result,null)
    else {
      const {word,literalLength}=result
      assert.equal(word.length,n)
      if (macro && n===3 && base===2) {
        assert.equal(word,'1@1')
        assert.equal(literalLength,4n)
      } else if (macro && n>=4) {
        const length=base===10?4n*10n**BigInt(n-3)+1n:2n**BigInt(n-1)+2n
        assert.equal(literalLength,length)
      } else assert.equal(literalLength,BigInt(n))
    }
  }
}
assert.equal(winner(12).word,'(0)(1)(2)[9]')
assert.equal(winner(13).word,'(0,0)(1,1)[9]')
assert.equal(winner(20).word,'(0,0,0)(1,1,1)[9999]')
assert.equal(winner(8,2).word,'#00#11@1')
assert.equal(winner(20,10,true).literalLength,400000000000000001n)
console.log('Winner lengths OK')
