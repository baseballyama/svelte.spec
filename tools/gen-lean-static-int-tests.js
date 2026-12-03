#!/usr/bin/env node
// Generates tests/suite/90-formal-static-int from the Lean model of the runes of Svelte modules
// (formal/lean/SvelteStatic/ModRunes.lean, `svelte-model check-module-runes`, Annex D,
// sec-annex-d-static-es).
//
//   node tools/gen-lean-static-int-tests.js [--out DIR] [--clean] [--exe PATH]
//
// Each case is a Svelte module (`main.svelte.js`) that places one rune call (or a rune name) in
// one syntactic position: declarations at the top level, in functions, blocks, `for` heads and
// class static blocks; expression statements (first statement of a function body or not);
// arguments, operands, object and array literals, assignments, default parameters, `return`,
// sequences, arrow expression bodies; class fields (plain, static, computed); state fields of
// constructors and the other assignments in constructors; optional calls; and the keypaths and
// argument counts of sec-runes-early-errors. The model decides each case: a module with errors
// of exactly one code is a `compile-error` test, one with errors of several codes is left out,
// one with warnings only a `compile-warning` test, and one with no diagnostic a `compile` test.
// Each test cites the requirements that decide its outcome.
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { moduleInput } from './lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');
const DIR = '90-formal-static-int';
const args = process.argv.slice(2);
const opt = (k, d) => (args.includes(`--${k}`) ? args[args.indexOf(`--${k}`) + 1] : d);
const out = path.resolve(opt('out', path.join(SUITE, DIR)));
const exe = path.resolve(opt('exe', path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model')));
const clean = args.includes('--clean');

/** The rune calls: key, call text, rune, the requirements of its valid placements. */
const RUNES = [
	{ k: 'state', call: '$state(0)', rune: '$state', ok: ['state.placement.valid'] },
	{ k: 'state-raw', call: '$state.raw(0)', rune: '$state.raw', ok: ['state.placement.valid'] },
	{ k: 'derived', call: '$derived(1)', rune: '$derived', ok: ['derived.placement.valid'] },
	{ k: 'derived-by', call: '$derived.by(() => 1)', rune: '$derived.by', ok: ['derived.placement.valid'] },
	{ k: 'effect', call: '$effect(() => {})', rune: '$effect', ok: ['effect.placement'] },
	{ k: 'effect-pre', call: '$effect.pre(() => {})', rune: '$effect.pre', ok: ['effect.placement'] },
	{ k: 'props', call: '$props()', rune: '$props', ok: [] },
	{ k: 'props-id', call: '$props.id()', rune: '$props.id', ok: [] },
	{ k: 'bindable', call: '$bindable()', rune: '$bindable', ok: [] },
	{ k: 'host', call: '$host()', rune: '$host', ok: [] },
	{ k: 'inspect-trace', call: '$inspect.trace()', rune: '$inspect.trace', ok: ['inspect.trace.early.placement'] },
	{ k: 'snapshot', call: '$state.snapshot(1)', rune: '$state.snapshot', ok: ['state.snapshot.anywhere', 'state.rune.arguments-snapshot'] },
	{ k: 'effect-root', call: '$effect.root(() => {})', rune: '$effect.root', ok: ['effect.root', 'effect.root.arguments'] },
	{ k: 'effect-tracking', call: '$effect.tracking()', rune: '$effect.tracking', ok: ['state.rune.no-arguments'] }
];

/** The positions: key, source with `R` for the call, description. */
const POSITIONS = [
	['top-let', 'let x = R;\nexport { x };', 'the initializer of a top-level let declaration'],
	['top-const', 'const x = R;\nexport { x };', 'the initializer of a top-level const declaration'],
	['fn-var', 'export function f() {\n\tvar x = R;\n\treturn x;\n}', 'the initializer of a var declaration in a function'],
	['pattern', 'let { a } = R;\nexport { a };', 'the initializer of a declaration with an object pattern'],
	['block', '{\n\tlet x = R;\n\tconsole.log(x);\n}', 'the initializer of a declaration in a block'],
	['for-init', 'for (let i = R; ; ) {\n\tbreak;\n}', 'the initializer of a for statement'],
	['static-block', 'export class C {\n\tstatic {\n\t\tlet x = R;\n\t\tconsole.log(x);\n\t}\n}', 'a declaration in a class static block'],
	['top-statement', 'R;', 'an expression statement at the top level'],
	['fn-first', 'export function f() {\n\tR;\n}', 'the first statement of a function body'],
	['fn-second', 'export function f() {\n\tlet a = 1;\n\tR;\n\treturn a;\n}', 'a statement of a function body after another statement'],
	['arrow-first', 'export const f = () => {\n\tR;\n};', 'the first statement of the block body of an arrow function'],
	['arrow-expr', 'export const f = () => R;', 'the expression body of an arrow function'],
	['argument', 'console.log(R);', 'an argument of a call'],
	['operand', 'export let x = Math.random() > 0.5 ? R : 1;', 'an operand of a conditional expression'],
	['object', 'export const o = { a: R };', 'a property value of an object literal'],
	['array', 'export const a = [R];', 'an element of an array literal'],
	['assign-var', 'let x;\nx = R;\nexport { x };', 'the right operand of an assignment to a variable'],
	['default-param', 'export function f(a = R) {\n\treturn a;\n}', 'the default value of a parameter'],
	['return', 'export function f() {\n\treturn R;\n}', 'the argument of a return statement'],
	['sequence', '(0, R);', 'an operand of a sequence expression'],
	['field', 'export class C {\n\tx = R;\n}', 'the value of a class field'],
	['field-static', 'export class C {\n\tstatic x = R;\n}', 'the value of a static class field'],
	['field-computed', "export class C {\n\t['x'] = R;\n}", 'the value of a computed class field'],
	['ctor-this', 'export class C {\n\tconstructor() {\n\t\tthis.x = R;\n\t}\n}', 'an assignment to a member of this in a constructor'],
	['ctor-return', 'export class C {\n\tconstructor() {\n\t\treturn this.x = R;\n\t}\n}', 'an assignment to a member of this returned from a constructor'],
	['ctor-other', 'const other = {};\nexport class C {\n\tconstructor() {\n\t\tother.x = R;\n\t}\n}', 'an assignment to a member of another object in a constructor'],
	['ctor-compound', 'export class C {\n\tconstructor() {\n\t\tthis.x ||= R;\n\t}\n}', 'a compound assignment to a member of this in a constructor'],
	['method', 'export class C {\n\tm() {\n\t\tthis.x = R;\n\t}\n}', 'an assignment to a member of this in a method'],
	['ctor-paren', 'export class C {\n\tconstructor() {\n\t\t(this.x = R);\n\t}\n}', 'a parenthesized assignment to a member of this that is the expression of a statement of a constructor'],
	['ctor-member', 'export class C {\n\tconstructor() {\n\t\t(this.x = R).y;\n\t}\n}', 'an assignment to a member of this that is the object of a member access in a constructor'],
	['ctor-callee', 'export class C {\n\tconstructor() {\n\t\t(this.x = R)();\n\t}\n}', 'an assignment to a member of this that is the callee of a call in a constructor'],
	['ctor-sequence', 'export class C {\n\tconstructor() {\n\t\tthis.x = R, this.y = 1;\n\t}\n}', 'an assignment to a member of this that is an operand of a sequence in a constructor']
];

/** The other cases: key, source, requirements, description. */
const OTHERS = [
	['optional-state', 'let x = $state?.(0);\nexport { x };', ['state.placement.optional-call'], 'an optional $state call as the initializer of a declaration'],
	['optional-snapshot', 'export const s = $state.snapshot?.(1);', ['state.rune.optional-call'], 'an optional $state.snapshot call'],
	['args-state-two', 'export let x = $state(1, 2);', ['state.rune.arguments-state'], '$state with two arguments'],
	['args-state-raw-two', 'export let x = $state.raw(1, 2);', ['state.rune.arguments-state'], '$state.raw with two arguments'],
	['args-derived-none', 'export const d = $derived();', ['derived.arguments'], '$derived without argument'],
	['args-derived-two', 'export const d = $derived(1, 2);', ['derived.arguments'], '$derived with two arguments'],
	['args-effect-none', '$effect();', ['effect.arguments'], '$effect without argument'],
	['args-effect-root-none', '$effect.root();', ['effect.root.arguments'], '$effect.root without argument'],
	['args-snapshot-none', 'export const s = $state.snapshot();', ['state.rune.arguments-snapshot'], '$state.snapshot without argument'],
	['args-snapshot-two', 'export const s = $state.snapshot(1, 2);', ['state.rune.arguments-snapshot'], '$state.snapshot with two arguments'],
	['args-tracking-one', 'export const t = $effect.tracking(1);', ['state.rune.no-arguments'], '$effect.tracking with an argument'],
	['args-trace-two', 'export function f() {\n\t$inspect.trace(1, 2);\n}', ['inspect.trace.early.arguments'], '$inspect.trace with two arguments'],
	['args-inspect-none', '$inspect();', ['inspect.early.arguments'], '$inspect without argument'],
	['spread-state', 'const a = [1];\nexport let x = $state(...a);', ['state.rune.spread'], '$state with a spread argument'],
	['spread-derived', 'const a = [1];\nexport const d = $derived(...a);', ['state.rune.spread'], '$derived with a spread argument'],
	['spread-inspect', 'const a = [1];\n$inspect(...a);', ['inspect.early.arguments', 'state.rune.spread'], '$inspect with a spread argument'],
	['name-state-foo', 'export let x = $state.foo(0);', ['state.rune.invalid-name'], '$state.foo'],
	['name-props-foo', 'export let x = $props.foo();', ['state.rune.invalid-name'], '$props.foo'],
	['name-state-raw-foo', 'export let x = $state.raw.foo(0);', ['state.rune.invalid-name'], '$state.raw.foo'],
	['name-frozen', 'export let x = $state.frozen(0);', ['state.rune.renamed-state-frozen'], '$state.frozen'],
	['name-active', 'export const a = $effect.active();', ['state.rune.renamed-effect-active'], '$effect.active'],
	['name-is', 'export const a = $state.is(1, 2);', ['state.rune.removed-state-is'], '$state.is'],
	['name-computed', "export let x = $state['raw'](0);", ['state.rune.computed-property'], "$state['raw']"],
	['bare-state', 'export const s = $state;', ['state.rune.missing-parentheses'], 'a rune name without a call'],
	['bare-typeof', 'export const t = typeof $derived;', ['state.rune.missing-parentheses'], 'typeof of a rune name'],
	['bare-new', 'export const s = new $state(0);', ['state.rune.missing-parentheses'], 'a rune name as the callee of new'],
	['bare-argument', 'console.log($effect);', ['state.rune.missing-parentheses-argument'], 'a rune name as an argument of a call'],
	['shadow-param', 'export function f($state) {\n\treturn $state(0);\n}', ['state.rune.shadowed'], 'a parameter named $state called in a function'],
	['shadow-inner', 'export function f() {\n\tfunction g($effect) {\n\t\treturn $effect(1, 2);\n\t}\n\treturn g;\n}', ['state.rune.shadowed'], 'a parameter named $effect of a nested function'],
	['props-bindable', 'let { a = $bindable() } = $props();\nexport { a };', ['props.early.placement'], '$bindable in the pattern of a $props() declaration'],
	['bindable-other', 'let { a = $bindable() } = {};\nexport { a };', ['bindable.early.location'], '$bindable as a default value of a pattern whose initializer is not $props()'],
	['props-spread', 'const a = [];\nexport const p = $props(...a);', ['props.early.spread-precedence', 'state.rune.spread'], '$props with a spread argument'],
	['host-args', 'export const h = $host(1);', ['host.early.arguments'], '$host with an argument'],
	['props-args', 'export const p = $props(1);', ['props.early.arguments', 'props.early.placement'], '$props with an argument'],
	['ctor-key-boolean', 'export class C {\n\tconstructor() {\n\t\tthis[true] = $state(0);\n\t}\n}', ['state.placement.valid'], 'a state field declared in a constructor with a computed boolean literal key (IsValidStateRunePlacement step 4.d)'],
	['ctor-key-null', 'export class C {\n\tconstructor() {\n\t\tthis[null] = $state(0);\n\t}\n}', ['state.placement.valid'], 'a state field declared in a constructor with a computed null literal key (IsValidStateRunePlacement step 4.d)'],
	['ctor-key-template', 'export class C {\n\tconstructor() {\n\t\tthis[`t`] = $state(0);\n\t}\n}', ['state.placement.invalid'], 'an assignment in a constructor whose computed key is a template literal (IsValidStateRunePlacement step 4.d)']
];

/** The requirements that define each code, by rune. */
function codeSpecs(code, rune) {
	const derived = rune === '$derived' || rune === '$derived.by';
	switch (code) {
		case 'state_invalid_placement':
			return [derived ? 'derived.placement.invalid' : 'state.placement.invalid'];
		case 'effect_invalid_placement':
			return ['effect.placement'];
		case 'props_invalid_placement':
			return ['props.early.placement'];
		case 'props_id_invalid_placement':
			return ['props.id.early.placement'];
		case 'bindable_invalid_location':
			return ['bindable.early.location'];
		case 'host_invalid_placement':
			return ['host.early.placement'];
		case 'inspect_trace_invalid_placement':
			return ['inspect.trace.early.placement'];
		case 'state_invalid_export':
			return ['source.module.state-invalid-export'];
		case 'derived_invalid_export':
			return ['source.module.derived-invalid-export'];
		case 'state_referenced_locally':
			return [derived ? 'derived.referenced-locally' : 'state.warn.referenced-locally'];
		default:
			return [];
	}
}

const cases = [];
for (const r of RUNES) {
	for (const [pk, tpl, pd] of POSITIONS) {
		const src = tpl.replace('R', r.call) + '\n';
		cases.push({ name: `${r.k}--${pk}`, src, base: ['source.module.runes'], rune: r, desc: `a Svelte module with ${r.call} as ${pd}` });
	}
}
for (const [k, src, spec, d] of OTHERS) cases.push({ name: `other--${k}`, src: src + '\n', base: spec, rune: null, desc: `a Svelte module with ${d}` });

const inputs = [];
for (const c of cases) inputs.push(await moduleInput(c.src));
const res = spawnSync(exe, ['check-module-runes'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 });
if (res.status !== 0) throw new Error(`svelte-model check-module-runes failed: ${res.stdout?.slice(0, 2000)} ${res.stderr?.slice(0, 2000)}`);
const outs = JSON.parse(res.stdout);

if (clean) fs.rmSync(out, { recursive: true, force: true });
let n = 0;
const kinds = {};
let skipped = 0;
cases.forEach((c, i) => {
	const ds = outs[i].diagnostics;
	const errs = [...new Set(ds.filter((d) => d.severity === 'error').map((d) => d.code))];
	const warns = ds.filter((d) => d.severity === 'warning').map((d) => d.code).sort();
	if (errs.length > 1) {
		skipped++;
		return;
	}
	let kind;
	let spec;
	let extra = '';
	if (errs.length === 1) {
		kind = 'compile-error';
		const s = c.rune ? codeSpecs(errs[0], c.rune.rune) : [];
		spec = [...new Set([...c.base, ...s])];
		extra = `\terror: { code: ${JSON.stringify(errs[0])} }\n`;
	} else if (warns.length) {
		kind = 'compile-warning';
		const w = c.rune ? warns.flatMap((x) => codeSpecs(x, c.rune.rune)) : [];
		spec = [...new Set([...c.base, ...(c.rune?.ok ?? []), ...w])];
		extra = `\twarnings: ${JSON.stringify(warns)}\n`;
	} else {
		kind = 'compile';
		spec = [...new Set([...c.base, ...(c.rune?.ok ?? [])])];
	}
	kinds[kind] = (kinds[kind] ?? 0) + 1;
	const dir = path.join(out, c.name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte.js'), c.src);
	const test =
		`// Generated by tools/gen-lean-static-int-tests.js from the Lean model of the runes of Svelte modules\n` +
		`// (formal/lean/SvelteStatic/ModRunes.lean, Annex D, \`check-module-runes\`). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n` +
		`export default defineTest({\n` +
		`\tspec: ${JSON.stringify(spec)},\n` +
		`\tdescription: ${JSON.stringify(c.desc + ' (generated from the Lean model)')},\n` +
		`\tkind: '${kind}'${extra ? ',\n' + extra.replace(/\n$/, '') : ''}\n` +
		`});\n`;
	fs.writeFileSync(path.join(dir, 'test.js'), test);
	n++;
});
console.log(`${DIR}: ${n} tests (${JSON.stringify(kinds)}), ${skipped} cases with errors of several codes left out`);
