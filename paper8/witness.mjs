// A literal formula for Fish 7 + 1 in Paper VIII's graph language.
// node witness.mjs [--emit]   (no dependencies)
// The emitter checks scope and counts the expanded tree, without evaluating V.
import assert from 'node:assert/strict'

let next = 2
const fresh = () => next++
const bind = f => bindN(f.length, vs => f(...vs))
const neg = p => ['!', p]
const and = (...ps) => ps.reduce((p, q) => ['&', p, q])
const or = (...ps) => neg(and(...ps.map(neg)))
const imp = (p, q) => neg(and(p, neg(q)))
const iff = (p, q) => and(imp(p, q), imp(q, p))
const all = f => neg(bindN(f.length, vs => neg(f(...vs))))
function bindN(n, f) {
  const vs = Array.from({length:n}, fresh)
  return vs.reduceRight((p, v) => ['E', v, p], f(vs))
}
// A derived term t is a callback specifying the unique value v by t(v).
const use = (t, f) => typeof t === 'number' ? f(t) : bind(v => and(t(v), f(v)))
const atom = tag => (x, y) => use(x, a => use(y, b => [tag, a, b]))
const eq = atom('='), mem = atom('M'), J = atom('J')
const each = (X, f) => all(x => imp(mem(x, X), f(x)))
const some = (X, f) => bind(x => and(mem(x, X), f(x)))
const ext = (X, f) => all(x => iff(mem(x, X), f(x)))
const subset = (x, y) => each(x, a => mem(a, y))
const succ = x => y => ext(y, a => or(mem(a, x), eq(a, x)))
const duo = (x,y) => z => ext(z, a => or(eq(a,x), eq(a,y)))
const pair = (x,y) => z => use(x, a => use(y, b =>
  use(duo(a,a), s => use(duo(a,b), t => duo(s,t)(z)))))
const key = (...xs) => xs.reduceRight((b, a) => pair(a,b))
const at = (f,...xs) => y => mem(pair(key(...xs), y), f)
const unique = (f,x) => bind(y => and(at(f,x)(y), all(z => imp(at(f,x)(z), eq(z,y)))))
const fn = (f,X,Y) => and(
  each(f, p => some(X, x => some(Y, y => eq(p, pair(x,y))))),
  each(X, x => unique(f,x)))
const space = (X,Y) => F => ext(F, f => fn(f,X,Y))
// Auxiliary tables need only be functional and total on the keys accessed.
const row = (f, xs, law) => and(unique(f,key(...xs)), use(at(f,...xs), law))
const seq = (w,N,z,start,step) => each(N,i =>
  row(w,[i], t => and(imp(eq(i,z), eq(t,start)), step(i,t,at(w,succ(i))))))

// With an assignment variable, define pure truth of code out instead.
// The dummy oracle index is 0 and oracle syntax is disabled.
// In the 'tower' mode J denotes a two-row predicate instead. Its row 1
// tests satisfaction for the language with the actual bracket graph.
function witness(out,assignment = null, tower = false) {
  const pure = assignment !== null
  const atoms = pure ? [eq,mem] : [eq,mem,null]
  return bind((z,N,d,H,plus,pow,iteration,E,A,mix,canonical,read,forms,free,truth) => {
    const one = succ(z), two = succ(one), three = succ(two)
    const add = (i,j) => at(plus,i,j)
    // Small integer expressions with shared intermediate results.
    function literal(n) {
      if (n === 0) return z
      return v => use(literal(n >> 1), t => eq(v, n%2 ? succ(add(t,t)) : add(t,t)))
    }
    const inductive = X => and(mem(z,X), each(X,i => mem(succ(i),X)))
    const basics = and(
      neg(bind(x => mem(x,z))), inductive(N), all(X => imp(inductive(X), subset(N,X))),
      tower ? eq(z,d) : pure ? bind(i => J(i,d)) : J(z,d),
      each(succ(d), i => row(H,[i], V =>
        ext(V, x => some(i, j => subset(x,at(H,j)))))),
      each(N,i => each(N,j => row(plus,[i,j], t => and(
        imp(eq(j,z),eq(t,i)),eq(at(plus,i,succ(j)),succ(t)))))),
      seq(pow,N,z,one,(i,t,u) => use(add(t,t), a =>
        use(add(a,a), b => eq(u,add(add(b,b),a))))))
    const W = at(H,d)
    const B = at(pow,literal(100))
    // Code a tree as (tag,(left,right)), using (subtree,0) for negation.
    // 'forms' contains (tree, exact cost). No string parsing is needed.
    const form = (p,c) => mem(pair(p,c),forms)
    const valid = p => some(N,c => form(p,c))
    const tag = (p,t,x,y) => eq(p,key(literal(t),x,y))
    const isFree = (p,i) => mem(pair(p,i),free)
    const sat = (p,f,a) => mem(key(p,f,a),truth)
    const assignments = space(N,W)
    const syntax = all(p => each(N,c => iff(form(p,c),or(
      some(N,i => some(N,j => and(or(...atoms.map((_,t) => tag(p,t,i,j))),
        eq(c,add(three,add(i,j)))))),
      bind(x => some(c,b => and(tag(p,3,x,z),form(x,b),eq(c,succ(b))))),
      bind((x,y) => some(c,b => some(c,h => and(tag(p,4,x,y),
        form(x,b),form(y,h),eq(c,succ(add(b,h))))))),
      some(N,i => bind(x => some(c,b => and(tag(p,5,i,x),
        form(x,b),eq(c,add(two,add(i,b)))))))
    ))))
    const family = (X,law) => u => and(fn(u,N,X),each(N,i => law(i,at(u,i))))
    if (tower) {
      const eligible = (b,m) => bind(p => and(some(succ(b),c => form(p,c)),
        each(N,i => imp(isFree(p,i),eq(i,z))),
        all(x => iff(J(pair(one,p),family(duo(x,x),(i,t) => eq(t,x))),eq(x,m)))))
      const step = (i,t,u) => and(or(eq(u,z),eligible(t,u)),mem(u,N),
        each(N,m => imp(eligible(t,m),mem(m,succ(u)))))
      // Free-variable recursion shared with the six-tag syntax, no satisfaction table.
      const fv = (p,law) => each(N,k => iff(isFree(p,k),law(k)))
      return and(basics,syntax,
        ...atoms.map((_,t) => each(N,i => each(N,j =>
          fv(key(literal(t),i,j),k => or(eq(k,i),eq(k,j)))))),
        all(x => imp(valid(x),and(
          fv(key(literal(3),x,z),k => isFree(x,k)),
          all(y => imp(valid(y),fv(key(literal(4),x,y),k => or(isFree(x,k),isFree(y,k))))),
          each(N,i => fv(key(literal(5),i,x),k => and(neg(eq(i,k)),isFree(x,k))))))),
        seq(iteration,N,z,B,step),eq(out,succ(at(iteration,literal(10)))))
    }
    // Only constrain free and truth on valid codes. For an atomic oracle
    // test, both input and output must be natural numbers.
    const val = (p,freeLaw,law) => and(
      each(N,i => iff(isFree(p,i),freeLaw(i))),
      each(at(A,z),f => each(assignments,a => iff(sat(p,f,a),law(f,a)))))
    const semantics = and(
      ...atoms.map((rel,t) =>
        each(N,i => each(N,j => use(key(literal(t),i,j), p =>
          val(p,k => or(eq(k,i),eq(k,j)), (f,a) => t === 2
            ? and(mem(at(a,i),N),at(f,at(a,i))(at(a,j)))
            : rel(at(a,i),at(a,j))))))),
      all(x => imp(valid(x),and(
        use(key(literal(3),x,z), p => val(p,k => isFree(x,k),
          (f,a) => neg(sat(x,f,a)))),
        all(y => imp(valid(y),use(key(literal(4),x,y), p =>
          val(p,k => or(isFree(x,k),isFree(y,k)),
            (f,a) => and(sat(x,f,a),sat(y,f,a)))))),
        each(N,i => use(key(literal(5),i,x), p =>
          val(p,k => and(neg(eq(i,k)),isFree(x,k)),
            (f,a) => some(assignments,b => and(sat(x,f,b),
              each(N,j => imp(neg(eq(i,j)),eq(at(a,j),at(b,j)))))))))
      ))))
    if (pure) return and(basics,row(A,[z],X => eq(X,duo(z,z))),
      syntax,semantics,valid(out),mem(assignment,assignments),sat(out,z,assignment))
    const named = (f,b,m) => bind(p => and(
      some(succ(b),c => form(p,c)),
      each(N,i => imp(isFree(p,i),eq(i,z))),
      each(assignments,a => iff(sat(p,f,a),eq(at(a,z),m)))))
    const oracle = Q => each(at(A,z),f => each(N,b =>
      some(N,t => and(or(eq(t,z),named(f,b,t)),
        each(N,m => imp(named(f,b,m),mem(m,succ(t)))),
        eq(at(at(Q,f),b),succ(t))))))

    // All type levels and all product coordinates of Paper VII.
    const T = (m,i) => at(E,m,i)
    const stream = (a,m) => and(
      each(a,p => some(N,i => some(T(m,i),x => eq(p,pair(i,x))))),
      each(N,i => unique(a,i)))
    const types = each(N,m => and(
      row(A,[m],X => and(imp(eq(m,z),eq(X,space(N,N))),
        ext(at(A,succ(m)),a => stream(a,m)))),
      each(N,i => row(E,[m,i],X => and(imp(eq(i,z),eq(X,at(A,m))),
        eq(T(m,succ(i)),space(X,X)))))))
    const M = (m,i,u,v) => at(mix,m,i,u,v)
    const mixes = each(N,m => each(N,i => use(T(m,i),X =>
      and(each(space(N,X),u => each(X,v =>
            row(mix,[m,i,u,v],w => mem(w,X)))),
          each(space(N,space(X,X)),u => each(space(X,X),v => each(X,x =>
            eq(at(M(m,succ(i),u,v),x),
              M(m,i,family(X,(j,t) => eq(t,at(at(u,j),x))),x)))))))))
    const base = each(space(N,at(A,z)),u => each(at(A,z),v =>
      each(N,x => eq(at(M(z,z,u,v),x),at(at(u,x),x)))))
    const product = each(N,m => use(at(A,succ(m)),X =>
      each(space(N,X),u => each(X,v => use(M(succ(m),z,u,v),w => and(
        eq(at(w,z),M(m,z,family(at(A,m),(j,t) => eq(t,at(at(u,j),z))),at(v,z))),
        each(N,i => eq(at(w,succ(i)),at(v,succ(i))))))))))
    const P = (p,m,i) => use(T(m,i),X => each(T(m,succ(i)),f =>
      bind(u => and(fn(u,N,space(X,X)),
        each(X,x => and(eq(at(at(u,z),x),x),each(N,j =>
          eq(at(at(u,succ(j)),x),at(f,at(at(u,j),x)))))),
        eq(at(p,f),M(m,succ(i),u,f))))))
    const D = (g,m) => each(at(A,succ(m)),a => bind(c => each(N,i => and(
      each(N,j => row(c,[i,j],v => and(mem(v,T(m,i)),imp(eq(j,z),eq(v,at(a,i))),
        eq(at(c,i,succ(j)),at(at(c,succ(i),j),at(a,i)))))),
      eq(at(at(g,a),i),M(m,i,family(T(m,i),(x,t) => or(
        and(mem(x,succ(i)),eq(t,at(a,i))),
        some(N,j => and(eq(x,add(succ(i),j)),eq(t,at(c,i,j)))))),at(a,i)))))))
    const streams = each(N,m => row(canonical,[m],a => and(
      mem(a,at(A,succ(m))),
      imp(eq(m,z),and(each(N,x => eq(at(at(a,z),x),succ(x))),oracle(at(a,one)))),
      eq(at(at(canonical,succ(m)),z),a),
      D(at(at(canonical,succ(m)),one),m),
      each(N,i => P(at(a,succ(succ(i))),m,i)))))
    const projections = each(N,m => each(at(A,m),a =>
      row(read,[m,a],v => and(imp(eq(m,z),eq(v,a)),
        each(at(A,succ(m)),b => imp(eq(at(b,z),a),eq(at(read,succ(m),b),v)))))))
    const fish = n => y => use(at(canonical,n),a =>
      eq(y,at(at(read,n,at(at(a,one),at(a,z))),n)))
    return and(basics,types,syntax,semantics,mixes,base,product,streams,projections,
      seq(iteration,N,z,B,(i,t,u) => eq(u,fish(t))),
      eq(out,succ(at(iteration,literal(63)))))
  })
}

// In this template J is the third relation slot, interpreted as pure truth.
function bracket(index,d) {
  return bind((z,N,H,C,f) => {
    const inductive = X => and(mem(z,X), each(X,i => mem(succ(i),X)))
    const trans = x => each(x,y => subset(y,x))
    const ord = x => and(trans(x),each(x,trans))
    const realizes = (p,a,y) => bind(b => and(J(p,b),at(b,z)(y),
      each(N,j => imp(neg(eq(j,z)),eq(at(a,j),at(b,j))))))
    const correct = W => all(p => each(space(N,W),a =>
      imp(bind(y => realizes(p,a,y)),some(W,y => realizes(p,a,y)))))
    return and(neg(bind(x => mem(x,z))),inductive(N),all(X => imp(inductive(X),subset(N,X))),
      ord(index),ord(d),each(succ(d), i => row(H,[i],V =>
        ext(V,x => some(i,j => subset(x,at(H,j)))))),
      correct(at(H,d)),mem(N,d),
      ext(C,i => and(mem(i,d),mem(N,i),correct(at(H,i)))),
      fn(f,index,C),each(C,j => some(index,i => eq(at(f,i),j))),
      each(index,i => each(index,j => iff(mem(i,j),mem(at(f,i),at(f,j))))))
  })
}

// A pure name for the characteristic-formula bound with translation slack.
function budget(out) {
  return bind((z,N,plus,mul,exp,tower,bounds) => {
    const one = succ(z)
    const add = (x,y) => at(plus,x,y)
    const times = (x,y) => at(mul,x,y)
    const square = x => times(x,x)
    function lit(n) {
      if (!n) return z
      return v => use(lit(n >> 1n), t => eq(v, n%2n ? succ(add(t,t)) : add(t,t)))
    }
    const inductive = X => and(mem(z,X),each(X,i => mem(succ(i),X)))
    const q = at(tower,lit(12n))
    return and(neg(bind(x => mem(x,z))),inductive(N),all(X => imp(inductive(X),subset(N,X))),
      each(N,i => each(N,j => and(
        row(plus,[i,j],t => and(imp(eq(j,z),eq(t,i)),eq(add(i,succ(j)),succ(t)))),
        row(mul,[i,j],t => and(imp(eq(j,z),eq(t,z)),eq(times(i,succ(j)),add(t,i)))),
        row(exp,[i,j],t => and(imp(eq(j,z),eq(t,one)),eq(at(exp,i,succ(j)),times(t,i))))))),
      seq(tower,N,z,one,(i,t,u) => eq(u,at(exp,lit(12n),t))),
      seq(bounds,N,z,at(exp,lit(2n),square(square(add(q,lit(100n))))),
        (i,t,u) => eq(u,at(exp,lit(2n),square(t)))),
      eq(out,times(lit(10n**10n),at(bounds,q))))
  })
}

// Reuse variable indices in disjoint scopes. Emit one character per symbol:
// unary i is i copies of '1' followed by '0'. Every traversal is a tree walk.
function measure(tree,emit=false,arity=1) {
  const env = new Map(Array.from({length:arity},(_,i)=>[i,i]))
  const counts = {length:0, rank:0, brackets:0, outputUses:0}
  const chunks = []
  function token(s) {
    counts.length += s.length
    chunks.push(s)
  }
  function variable(id) {
    assert(env.has(id), 'unbound variable ' + id)
    if (id === 0) counts.outputUses++
    token('1'.repeat(env.get(id))+'0')
  }
  function visit([tag,a,b]) {
    token(tag)
    switch (tag) {
      case 'E':
        assert(!env.has(a))
        env.set(a,env.size)
        variable(a)
        counts.rank = Math.max(counts.rank,env.size-arity)
        visit(b)
        env.delete(a)
        return
      case '!': visit(a); return
      case '&': visit(a); visit(b); return
      case 'J': counts.brackets++; break
      case '=': case 'M': break
      default: throw Error('bad tag')
    }
    variable(a); variable(b)
  }
  visit(tree)
  const text = chunks.join('')
  // Independently parse the concrete string; check the de Bruijn-like
  // canonical allocation (outer parameters first, then one slot per binder).
  let pos = 0, slots = 0
  const used = new Set()
  function readVar() {
    const start = pos
    while (text[pos] === '1') pos++
    assert.equal(text[pos++],'0')
    return pos - start - 1
  }
  function parse(depth) {
    const tag = text[pos++]
    if (tag === '!') return parse(depth)
    if (tag === '&') return Math.max(parse(depth),parse(depth))
    if (tag === 'E') {
      assert.equal(readVar(),depth+arity)
      return parse(depth+1)
    }
    assert(['=','M','J'].includes(tag))
    if (tag === 'J') slots++
    for (const v of [readVar(),readVar()]) {
      assert(v < arity+depth)
      if (v < arity) used.add(v)
    }
    return depth
  }
  assert.equal(parse(0),counts.rank)
  assert.equal(used.size,arity)
  assert.equal(slots,counts.brackets)
  assert.equal(pos,text.length)
  assert.equal(text.length,counts.length)
  if (emit) process.stdout.write(text)
  return counts
}
assert.equal(measure(bind(x => mem(x,0))).length,7)
assert.equal(measure(neg(eq(0,0))).length,4)
const result = measure(witness(0),process.argv.includes('--emit'))
assert.deepEqual(result,{length:1277906,rank:37,brackets:1,outputUses:1})
assert.equal(result.brackets,1)
assert(result.outputUses > 0 && Number.isSafeInteger(result.length))
assert(BigInt(result.length) < 10n**100n)
console.error('Fish 7 successor',result)
for (const [name,tree,arity] of [['T in J',witness(0,1),2],['J in T',bracket(0,1),2],
                                 ['tower',witness(0,null,true),1],['rank budget',budget(0),1]]) {
  const stats = measure(tree,false,arity)
  console.error(name,stats)
  assert.deepEqual([stats.length,stats.rank],{
    'T in J':[544603,33],'J in T':[47846,18],tower:[732394,34],'rank budget':[697872,52]
  }[name])
  if (name === 'rank budget') assert.equal(stats.brackets,0)
}
