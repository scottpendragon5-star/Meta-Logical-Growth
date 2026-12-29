// Build an auxiliary Lean module against the pinned upstream checkout.
// The source checkout is read only. Generated code stays under its .lake/.
// Run "lake build Z2BM4" in that checkout before invoking this script.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
const revision='9bd7bb00bf9f6f191be45704c38b9f019278765c'
if (!process.argv[2]) throw Error('Specify the path to apgoucher/z2_eq_bm4.')
const cwd=resolve(process.argv[2])
function git(...args) {
  return execFileSync('git',args,{cwd,encoding:'utf8'}).trim()
}
assert.equal(git('rev-parse','HEAD'),revision)
assert.equal(git('status','--porcelain','--untracked-files=no'),'','Use an unmodified checkout.')
const source=name=>readFileSync(join(cwd,'Z2BM4','Source',name+'.lean'),'utf8').replaceAll('\r','')
const s=source('IntrinsicSevenCompiler')
function between(file,start,stop) {
  const a=file.indexOf(start), b=file.indexOf(stop,a)
  assert(a>=0 && b>a,start)
  return file.slice(a,b)
}
function edit(file,before,after) {
  assert.equal(file.split(before).length,2,before)
  return file.replace(before,after)
}
// Reuse the upstream instruction bodies and their proofs. Change only the
// two numerical bounds. Isolate the resulting definitions in a new namespace.
let code=between(s,'open YesMetaZFC.Logic','abbrev Cmd')+
  '\nopen Item1IntrinsicSevenCompiler\n'+
  between(s,'variable {H : Hypotheses','def substitute')+
  between(s,'noncomputable def compile','end Item1IntrinsicSevenCompiler')
code=edit(code,'x.bound + f.bound + rank A + rank (A.imp B) + 4',
  'max (max (x.bound+2) (f.bound+1)) (max (rank A+1) (rank (A.imp B)+1))')
code=edit(code,'p.bound + rank a + 5','max (p.bound+1) (rank a+3)')
code=code.replace(/\bmp\b/g,'fastMp').replace(/\bgeneralize\b/g,'fastGen').replace(/\bcompile\b/g,'fastCompile')
// Transfer the empty-environment reading to arbitrary free contexts.
const context='open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge\nvariable {I : Structure sig}\n'
const readSentence=between(source('IntrinsicComprehensionLeaf'),'private theorem readSentence','/-- Assemble the exact')
const template=readFileSync(new URL('PaperXI.lean.in',import.meta.url),'utf8')
const result=edit(template,'-- INSERT PINNED CODE',
  'namespace PaperXI.Fast\n'+code+'\nend PaperXI.Fast\nnamespace PaperXI.Source\n'+context+'\nopen Item1IntrinsicQuantified\n'+readSentence+'\nend PaperXI.Source')
mkdirSync(join(cwd,'.lake','budget'),{recursive:true})
const path='.lake/budget/PaperXI.lean'
writeFileSync(join(cwd,path),result)
console.log('Checking against '+revision)
execFileSync('lake',['env','lean','-DwarningAsError=true',path],{cwd,stdio:'inherit'})
