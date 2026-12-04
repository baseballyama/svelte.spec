#!/usr/bin/env node
// Generates tests/suite/90-formal-static-unified from the unified check of the Lean static
// semantics (formal/lean/SvelteStatic/UnifiedFull.lean, UnifiedNames.lean, UnifiedModule.lean,
// Unified.lean; `svelte-model ast-int`, `check-unified`, `check-module-unified`; Annex D,
// sec-annex-d-static-unified).
//
//   node tools/gen-lean-static-unified-tests.js [--out DIR] [--clean]
//
// The cases: tag names at the edges of IsValidElementName and IsComponentName
// (markup.name.invalid, sec-isvalidelementname, sec-iscomponentname); `new C({ target })` with C
// the default import of a `.svelte` module, in a component and in a Svelte module
// (legacy.api.creation-warning); `$inspect.trace()` in generator functions and `$derived(await ...)`
// in Svelte modules (inspect.trace.early.generator, async.enable.required-derived); assignments to
// `const` and import bindings in Svelte modules (scope.assign.const, scope.assign.import,
// scope.assign.patterns); and the compile options of a module compilation
// (sec-validatecompileoptions with the module schema; only `experimental` and `rootDir`, the
// options that the harness passes to `compileModule`, tests/harness/compile.js). The model decides
// each case: a source
// text with errors of exactly one code is a `compile-error` test, one with errors of several codes
// is left out, one with warnings only a `compile-warning` test (the exact multiset of warnings),
// one with no diagnostic a `compile` test with `warnings: []` (no warning at all). Each test cites
// the requirement of every code it expects (`CODE_REQ`). Left out: the cases whose outcome Annex E
// leaves implementation-defined (a `const` binding inside a rest element, a destructuring default
// or the head of a `for`-`of` statement; spec/94-annex-e-implementation-defined/03-scoping.md).
// legacy.api.creation-warning reads "the default import" as an ImportedDefaultBinding, so
// `import { default as App }` is generated as a case without the warning.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { warningCodes } from './lean-check/codes.js';
import { a11yCodes } from './lean-check/a11y.js';
import { unifiedComponents, unifiedModules } from './lean-check/unified-run.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');
const DIR = '90-formal-static-unified';
const args = process.argv.slice(2);
const opt = (k, d) => (args.includes(`--${k}`) ? args[args.indexOf(`--${k}`) + 1] : d);
const out = path.resolve(opt('out', path.join(SUITE, DIR)));
const clean = args.includes('--clean');

/** Tag names: key, name, requirements, description. */
const NAMES = [
	['dash-end', 'a-', ['markup.name.valid-forms'], 'a custom element name that ends with its first `-`'],
	['dash-dot', 'a-.', ['markup.name.valid-forms'], 'a custom element name with `.` after the `-`'],
	['dash-underscore', 'a-_', ['markup.name.valid-forms'], 'a custom element name with `_` after the `-`'],
	['dash-dashes', 'a-b-c', ['markup.name.valid-forms'], 'a custom element name with two `-`'],
	['dash-b7', 'a-·', ['markup.name.valid-forms'], 'a custom element name with U+00B7 after the `-`'],
	['dash-c0', 'a-À', ['markup.name.valid-forms'], 'a custom element name with U+00C0 after the `-`'],
	['dash-d7', 'a-×', ['markup.name.invalid'], 'a name with U+00D7 (outside the ranges of IsValidElementName) after the `-`'],
	['dash-37e', 'a-;', ['markup.name.invalid'], 'a name with U+037E (outside the ranges of IsValidElementName) after the `-`'],
	['dash-300', 'a-̀', ['markup.name.valid-forms'], 'a custom element name with U+0300 after the `-`'],
	['dash-200c', 'a-‌', ['markup.name.valid-forms'], 'a custom element name with U+200C after the `-`'],
	['dash-2040', 'a-⁀', ['markup.name.valid-forms'], 'a custom element name with U+2040 after the `-`'],
	['dash-2041', 'a-⁁', ['markup.name.invalid'], 'a name with U+2041 (outside the ranges of IsValidElementName) after the `-`'],
	['dash-astral', 'a-\u{1F600}', ['markup.name.valid-forms'], 'a custom element name with U+1F600 after the `-`'],
	['dash-plane-15', 'a-\u{F0000}', ['markup.name.invalid'], 'a name with U+F0000 (above U+EFFFF) after the `-`'],
	['ns-two', 'a:bc', ['markup.name.valid-forms'], 'a name with a namespace prefix and a local part of two letters'],
	['ns-one', 'a:b', ['markup.name.invalid'], 'a name with a namespace prefix and a local part of one letter'],
	['ns-digits', 'a1:b2', ['markup.name.valid-forms'], 'a name with a namespace prefix with digits'],
	['ns-dash', 'a:b-c', ['markup.name.valid-forms'], 'a name with a namespace prefix and a `-` inside the local part'],
	['ns-dash-end', 'a:bc-', ['markup.name.invalid'], 'a name with a namespace prefix and a local part that ends with `-`'],
	['ns-dash-start', 'a:-bc', ['markup.name.invalid'], 'a name with a namespace prefix and a local part that starts with `-`'],
	['ns-two-colons', 'a:b:c', ['markup.name.invalid'], 'a name with two `:`'],
	['ns-dash-prefix', 'a-b:c', ['markup.name.invalid'], 'a name with a `-` before its `:`'],
	['upper-dash', 'A-b', ['markup.name.valid-forms'], 'a name that starts with an uppercase letter and contains `-`'],
	['upper-dollar', 'A$', ['markup.name.invalid'], 'a component name that ends with `$`'],
	['upper-non-ascii', 'Ä', ['markup.name.invalid'], 'a component name that is the non-ASCII uppercase letter U+00C4'],
	['upper-non-ascii-dash', 'Ä-b', ['markup.name.invalid'], 'a name that starts with U+00C4 and contains `-`'],
	['titlecase', 'ǅ', ['markup.name.invalid'], 'a name that is U+01C5 (General_Category Lt, not Lu)'],
	['letter-number', 'Ⅰ', ['markup.name.invalid'], 'a name that is U+2160 (ID_Start, General_Category Nl)'],
	['letter-number-dotted', 'Ⅰ.a', ['markup.name.invalid'], 'a dotted name that starts with U+2160 (ID_Start)'],
	['dotted', 'a.b', ['markup.name.invalid'], 'a dotted lowercase name'],
	['dotted-non-ascii', 'é.x', ['markup.name.invalid'], 'a dotted name that starts with U+00E9'],
	['dotted-dollar', 'a.$b', ['markup.name.invalid'], 'a dotted name whose second part starts with `$`'],
	['dotted-end', 'a.', ['markup.name.invalid'], 'a name that ends with `.`'],
	['dotted-double', 'a..b', ['markup.name.invalid'], 'a name with two consecutive `.`'],
	['dotted-underscore', '_a.b', ['markup.name.invalid'], 'a dotted name that starts with `_` (not ID_Start)'],
	['dotted-dollar-start', '$a.b', ['markup.name.invalid'], 'a dotted name that starts with `$` (not ID_Start)']
];

/** Components: key, source, requirements, description. */
const COMPONENTS = [
	...NAMES.map(([k, n, spec, d]) => [`name--${k}`, `<${n}></${n}>\n`, spec, `a component with an element named ${JSON.stringify(n)}: ${d}`]),
	['creation--basic', "<script>\n\timport App from './App.svelte';\n\tnew App({ target: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a component that creates a component with new and a target'],
	['creation--method', "<script>\n\timport App from './App.svelte';\n\tnew App({ target() {} });\n</script>\n", ['legacy.api.creation-warning'], 'a component that creates a component with new and a method named target'],
	['creation--spread', "<script>\n\timport App from './App.svelte';\n\tconst o = {};\n\tnew App({ ...o, target: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a component that creates a component with new and a target after a spread'],
	['creation--parenthesized', "<script>\n\timport App from './App.svelte';\n\t(new App({ target: document.body }));\n</script>\n", ['legacy.api.creation-warning'], 'a component that creates a component with a parenthesized new expression'],
	['creation--string-key', "<script>\n\timport App from './App.svelte';\n\tnew App({ ['target']: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a new expression whose target key is a computed string literal'],
	['creation--two-arguments', "<script>\n\timport App from './App.svelte';\n\tnew App({ target: document.body }, 1);\n</script>\n", ['legacy.api.creation-warning'], 'a new expression with two arguments'],
	['creation--uppercase-extension', "<script>\n\timport App from './App.SVELTE';\n\tnew App({ target: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a new expression whose callee is imported from a specifier ending with `.SVELTE`'],
	['creation--computed-identifier-key', "<script>\n\timport App from './App.svelte';\n\tconst target = 'target';\n\tnew App({ [target]: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a new expression whose key is the computed property name [target], which is the identifier target'],
	['creation--default-as', "<script>\n\timport { default as App } from './App.svelte';\n\tnew App({ target: document.body });\n</script>\n", ['legacy.api.creation-warning'], 'a new expression whose callee is imported with { default as App }, which is not an ImportedDefaultBinding'],
	['creation--shadowed', "<script>\n\timport App from './App.svelte';\n\tfunction f(App) {\n\t\tnew App({ target: document.body });\n\t}\n\tf;\n</script>\n", ['legacy.api.creation-warning'], 'a new expression whose callee is a parameter that shadows the import'],
	['creation--handler', "<script>\n\timport App from './App.svelte';\n</script>\n\n<button onclick={() => { new App({ target: document.body }); }}>x</button>\n", ['legacy.api.creation-warning'], 'a component that creates a component in an event handler of the template']
];

/** Svelte modules: key, source, compile options, requirements, description. */
const MODULES = [
	['creation--basic', "import App from './App.svelte';\nnew App({ target: document.body });\n", undefined, ['legacy.api.creation-warning'], 'a module that creates a component with new and a target'],
	['creation--in-function', "import App from './App.svelte';\nexport function mount() {\n\tnew App({ target: document.body });\n}\n", undefined, ['legacy.api.creation-warning'], 'a module that creates a component with new in a function'],
	['creation--computed-identifier-key', "import App from './App.svelte';\nconst target = 'target';\nnew App({ [target]: document.body });\n", undefined, ['legacy.api.creation-warning'], 'a module with a new expression whose key is the computed property name [target], which is the identifier target'],
	['creation--not-default', "import { App } from './App.svelte';\nnew App({ target: document.body });\n", undefined, ['legacy.api.creation-warning'], 'a module that creates an instance of a named import'],
	['trace--generator', 'export function* g() {\n\t$inspect.trace();\n\tyield 1;\n}\n', undefined, ['source.module.runes', 'inspect.trace.early.generator'], 'a module with $inspect.trace() first in a generator function'],
	['trace--async-generator', 'export async function* g() {\n\t$inspect.trace();\n\tyield 1;\n}\n', undefined, ['source.module.runes', 'inspect.trace.early.generator'], 'a module with $inspect.trace() first in an async generator function'],
	['trace--generator-expression', 'export const g = function* () {\n\t$inspect.trace();\n\tyield 1;\n};\n', undefined, ['source.module.runes', 'inspect.trace.early.generator'], 'a module with $inspect.trace() first in a generator function expression'],
	['trace--generator-method', 'export const o = {\n\t*g() {\n\t\t$inspect.trace();\n\t\tyield 1;\n\t}\n};\n', undefined, ['source.module.runes', 'inspect.trace.early.generator'], 'a module with $inspect.trace() first in a generator method'],
	['trace--function', 'export function f() {\n\t$inspect.trace();\n\treturn 1;\n}\n', undefined, ['source.module.runes', 'inspect.trace.early.placement'], 'a module with $inspect.trace() first in a function that is not a generator'],
	['derived-await--top', 'const p = Promise.resolve(1);\nconst d = $derived(await p);\nexport function f() {\n\treturn d;\n}\n', undefined, ['source.module.runes', 'async.enable.required-derived'], 'a module with $derived(await p) at the top level'],
	['derived-await--async-function', 'export async function f(p) {\n\tconst d = $derived(await p);\n\treturn d;\n}\n', undefined, ['source.module.runes', 'async.enable.required-derived'], 'a module with $derived(await p) in an async function, without experimental.async'],
	['derived-await--enabled', 'export async function f(p) {\n\tconst d = $derived(await p);\n\treturn d;\n}\n', '{ experimental: { async: true } }', ['source.module.runes', 'async.enable.required-derived'], 'a module with $derived(await p) in an async function, with experimental.async'],
	['derived-await--nested-function', 'export function f(g) {\n\tconst d = $derived(g(async () => await 1));\n\treturn d;\n}\n', undefined, ['source.module.runes', 'async.enable.required-derived'], 'a module with $derived whose await is inside a nested async function'],
	['const--nested-function', 'const x = 1;\nexport function f() {\n\tx = 2;\n}\n', undefined, ['scope.assign.const'], 'a module that assigns a top-level const in a function'],
	['const--local', 'export function f() {\n\tconst a = 1;\n\ta = 2;\n}\n', undefined, ['scope.assign.const'], 'a module that assigns a const declared in the same function'],
	['const--update', 'export function f() {\n\tconst a = 1;\n\ta++;\n}\n', undefined, ['scope.assign.const'], 'a module that increments a const'],
	['const--logical', 'const a = 1;\nexport function f() {\n\ta ??= 2;\n}\n', undefined, ['scope.assign.const'], 'a module with a logical assignment to a const'],
	['const--array-pattern', 'const a = 1;\nexport function f() {\n\t[a] = [2];\n}\n', undefined, ['scope.assign.const', 'scope.assign.patterns'], 'a module that assigns a const through an array pattern'],
	['const--object-pattern', 'const a = 1;\nexport function f() {\n\t({ a } = { a: 2 });\n}\n', undefined, ['scope.assign.const', 'scope.assign.patterns'], 'a module that assigns a const through an object pattern'],
	['const--for-of-body', 'export function f() {\n\tfor (const k of [1]) {\n\t\tk = 2;\n\t}\n}\n', undefined, ['scope.assign.const'], 'a module that assigns the const binding of a for-of statement in its body'],
	['const--member', 'const a = {};\nexport function f() {\n\ta.b = 2;\n}\n', undefined, ['scope.assign.const'], 'a module that assigns a property of a const object'],
	['const--shadowed', 'const a = 1;\nexport function f(a) {\n\ta = 2;\n\treturn a;\n}\n', undefined, ['scope.assign.const'], 'a module that assigns a parameter that shadows a const'],
	['const--let', 'let a = 1;\nexport function f() {\n\ta = 2;\n}\nexport { a };\n', undefined, ['scope.assign.const'], 'a module that assigns a let binding'],
	['import--default', "import d from './x.js';\nexport function f() {\n\td = 1;\n}\n", undefined, ['scope.assign.import'], 'a module that assigns a default import'],
	['import--namespace', "import * as ns from './x.js';\nexport function f() {\n\tns = 1;\n}\n", undefined, ['scope.assign.import'], 'a module that assigns a namespace import'],
	['import--namespace-member', "import * as ns from './x.js';\nexport function f() {\n\tns.a = 1;\n}\n", undefined, ['scope.assign.import'], 'a module that assigns a property of a namespace import'],
	['options--unrecognised-experimental', 'export const a = 1;\n', '{ experimental: { asyncc: true } }', ['options.compile.unrecognised'], 'a module compiled with a misspelled option name inside experimental'],
	['options--experimental-async-number', 'export const a = 1;\n', '{ experimental: { async: 1 } }', ['options.compile.invalid-value'], 'a module compiled with experimental.async: 1'],
	['options--root-dir', 'export const a = 1;\n', '{ rootDir: 1 }', ['options.compile.invalid-value'], 'a module compiled with a rootDir that is not a string'],
	['options--custom-renderer-number', 'export const a = 1;\n', '{ experimental: { customRenderer: 1 } }', ['options.compile.invalid-value', 'options.compile.custom-renderer-value'], 'a module compiled with a customRenderer that is a number'],
	['options--custom-renderer-dot', 'export const a = 1;\n', "{ experimental: { customRenderer: '..' } }", ['options.compile.invalid-value', 'options.compile.custom-renderer-value'], 'a module compiled with the customRenderer ".."']
];

/** The requirement that each expected code observes (cited by every test that expects it). */
const CODE_REQ = {
	tag_invalid_name: 'markup.name.invalid',
	legacy_component_creation: 'legacy.api.creation-warning',
	inspect_trace_invalid_placement: 'inspect.trace.early.placement',
	inspect_trace_generator: 'inspect.trace.early.generator',
	experimental_async: 'async.enable.required-derived',
	constant_assignment: 'scope.assign.const',
	state_referenced_locally: 'state.warn.referenced-locally',
	options_unrecognised: 'options.compile.unrecognised',
	options_invalid_value: 'options.compile.invalid-value'
};

const warnings = warningCodes(ROOT);
const a11y = a11yCodes(path.join(ROOT, 'formal/lean'));
// eslint-disable-next-line no-eval
const evalOptions = (s) => (s === undefined ? {} : (0, eval)(`(${s})`));
const comps = COMPONENTS.map(([k, source, spec, desc]) => ({ name: `component--${k}`, file: 'main.svelte', source, spec, desc, co: {}, coText: undefined, filename: path.join(out, `component--${k}`, 'main.svelte') }));
const mods = MODULES.map(([k, source, coText, spec, desc]) => ({ name: `module--${k}`, file: 'main.svelte.js', source, spec, desc, co: evalOptions(coText), coText, filename: path.join(out, `module--${k}`, 'main.svelte.js') }));
await unifiedComponents(comps, { warnings, a11y });
await unifiedModules(mods, { warnings });

if (clean) fs.rmSync(out, { recursive: true, force: true });
let n = 0;
let skipped = 0;
const kinds = {};
for (const c of [...comps, ...mods]) {
	let errs;
	let warns;
	if (c.syntax) {
		errs = [c.syntax.code];
		warns = [];
	} else if (c.acornRejects) {
		errs = ['js_parse_error'];
		warns = [];
	} else {
		if (!c.out || c.out.error) throw new Error(`${c.name}: ${c.out?.error ?? 'no output'}`);
		errs = [...new Set(c.out.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code))];
		warns = c.out.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).sort();
	}
	if (errs.length > 1) {
		skipped++;
		continue;
	}
	let kind;
	let extra = '';
	if (errs.length === 1) {
		kind = 'compile-error';
		extra = `\terror: { code: ${JSON.stringify(errs[0])} }`;
	} else if (warns.length) {
		kind = 'compile-warning';
		extra = `\twarnings: ${JSON.stringify(warns)}`;
	} else {
		kind = 'compile';
		extra = '\twarnings: []';
	}
	for (const code of [...errs, ...warns]) {
		const req = CODE_REQ[code];
		if (!req) throw new Error(`${c.name}: no requirement for the expected code ${code}`);
		if (!c.spec.includes(req) && !(code === 'constant_assignment' && c.spec.includes('scope.assign.import'))) c.spec = [...c.spec, req];
	}
	kinds[kind] = (kinds[kind] ?? 0) + 1;
	const dir = path.join(out, c.name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, c.file), c.source);
	const fields = [`\tspec: ${JSON.stringify(c.spec)}`, `\tdescription: ${JSON.stringify(c.desc + ' (generated from the Lean model)')}`, `\tkind: '${kind}'`];
	if (c.coText) fields.push(`\tcompileOptions: ${c.coText}`);
	if (extra) fields.push(extra);
	const test =
		`// Generated by tools/gen-lean-static-unified-tests.js from the unified check of the Lean static\n` +
		`// semantics (formal/lean/SvelteStatic/UnifiedFull.lean, Annex D). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n` +
		`export default defineTest({\n${fields.join(',\n')}\n});\n`;
	fs.writeFileSync(path.join(dir, 'test.js'), test);
	n++;
}
console.log(`${DIR}: ${n} tests (${JSON.stringify(kinds)}), ${skipped} cases with errors of several codes left out`);
