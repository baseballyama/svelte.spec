/**
 * Public API for conformance test definitions (`import { defineTest } from '#harness'`).
 *
 * See CONTRIBUTING.md section 6.2 and tests/harness/README.md for the meaning of every field.
 */

/** @typedef {'runtime' | 'ssr' | 'compile' | 'compile-error' | 'compile-warning'} TestKind */
/** @typedef {'client' | 'server' | 'hydrate'} RuntimeMode */
/** @typedef {'language' | 'diagnostic' | 'reference'} ConformanceLevel */

/**
 * Conformance levels, from the weakest to the strictest (spec clause sec-conformance-levels).
 * Each level includes the requirements of the levels before it.
 * @type {ConformanceLevel[]}
 */
export const LEVELS = ['language', 'diagnostic', 'reference'];

/**
 * @typedef {object} TestContext
 * @property {HTMLElement} target the mount target (a `<main>` element)
 * @property {typeof import('node:assert/strict') & { htmlEqual(actual: string, expected: string, message?: string): void }} assert
 * @property {(fn?: () => any) => any} flushSync `flushSync` of the implementation under test
 * @property {() => Promise<void>} tick `tick` of the implementation under test
 * @property {{ tick(ms: number): void, readonly time: number }} raf fake animation clock
 * @property {any[]} logs captured `console.log` calls
 * @property {string[]} warnings captured runtime warning codes
 * @property {any} window the jsdom window
 * @property {Document} document the jsdom document
 * @property {RuntimeMode} mode
 * @property {Record<string, any>} props the props object passed to the component
 * @property {any} instance the value returned by `mount()` / `hydrate()` (component exports)
 * @property {any} [module] module tests only: namespace of the compiled main.svelte.js
 * @property {ConformanceLevel} level the conformance level the suite is run at
 */

/**
 * @typedef {object} ServerTestContext
 * @property {string} html the rendered body
 * @property {string} head the rendered head
 * @property {TestContext['assert']} assert
 * @property {any[]} logs
 * @property {string[]} warnings
 * @property {Record<string, any>} props
 * @property {'server'} mode
 * @property {any} [module] module tests only: namespace of the server-compiled main.svelte.js
 * @property {ConformanceLevel} level the conformance level the suite is run at
 */

/**
 * @typedef {object} TestDefinition
 * @property {string[]} spec clause ids and/or requirement ids covered by the test
 * @property {string} [description]
 * @property {TestKind} kind
 * @property {RuntimeMode[]} [modes] runtime only, default ['client', 'server', 'hydrate']
 * @property {Record<string, any>} [compileOptions]
 * @property {Record<string, any>} [props]
 * @property {string} [html]
 * @property {string} [ssrHtml]
 * @property {string} [head] expected server-rendered head (ssr kind and runtime server mode)
 * @property {{ code: string }} [error] compile-error only
 * @property {string[]} [warnings] expected compile warning codes (order-insensitive multiset)
 * @property {string[] | Partial<Record<RuntimeMode, string[]>>} [runtimeWarnings]
 * @property {string | Partial<Record<RuntimeMode, string>>} [runtimeError]
 * @property {(ctx: TestContext) => any} [test]
 * @property {(ctx: ServerTestContext) => any} [testServer]
 * @property {number} [timeout] per-mode timeout in ms (default 5000)
 * @property {boolean} [isolate] run the test in a worker process of its own, so that runtime state it leaves behind cannot affect other tests
 * @property {ConformanceLevel} [level] lowest conformance level at which the test runs (default 'language')
 */

const KINDS = ['runtime', 'ssr', 'compile', 'compile-error', 'compile-warning'];
const MODES = ['client', 'server', 'hydrate'];

/** @type {Record<string, TestKind[] | 'all'>} */
const FIELDS = {
	spec: 'all',
	description: 'all',
	kind: 'all',
	compileOptions: 'all',
	timeout: 'all',
	level: 'all',
	isolate: ['runtime', 'ssr'],
	modes: ['runtime'],
	props: ['runtime', 'ssr'],
	html: ['runtime', 'ssr'],
	ssrHtml: ['runtime'],
	head: ['runtime', 'ssr'],
	error: ['compile-error'],
	warnings: ['runtime', 'compile', 'compile-warning'],
	runtimeWarnings: ['runtime', 'ssr'],
	runtimeError: ['runtime', 'ssr'],
	test: ['runtime'],
	testServer: ['runtime', 'ssr']
};

/**
 * @param {unknown} value
 * @returns {value is string[]}
 */
function is_string_array(value) {
	return Array.isArray(value) && value.every((v) => typeof v === 'string');
}

/**
 * Validates a test definition and returns a list of problems (empty when valid).
 * @param {any} def
 * @returns {string[]}
 */
export function validateTest(def) {
	/** @type {string[]} */
	const problems = [];

	if (!def || typeof def !== 'object') return ['test definition must be an object'];

	if (!KINDS.includes(def.kind)) {
		problems.push(`kind must be one of ${KINDS.join(', ')} (got ${JSON.stringify(def.kind)})`);
	}

	if (!is_string_array(def.spec) || def.spec.length === 0) {
		problems.push('spec must be a non-empty array of clause/requirement ids');
	}

	for (const key of Object.keys(def)) {
		const allowed = FIELDS[key];
		if (!allowed) {
			problems.push(`unknown field "${key}"`);
		} else if (allowed !== 'all' && KINDS.includes(def.kind) && !allowed.includes(def.kind)) {
			problems.push(`field "${key}" is not allowed for kind "${def.kind}"`);
		}
	}

	if (def.description !== undefined && typeof def.description !== 'string') {
		problems.push('description must be a string');
	}

	if (def.modes !== undefined) {
		if (!is_string_array(def.modes) || def.modes.length === 0) {
			problems.push('modes must be a non-empty array');
		} else {
			for (const m of def.modes) {
				if (!MODES.includes(m)) problems.push(`unknown mode "${m}"`);
			}
		}
	}

	if (def.compileOptions !== undefined && (typeof def.compileOptions !== 'object' || def.compileOptions === null)) {
		problems.push('compileOptions must be an object');
	}
	if (def.compileOptions?.generate !== undefined) {
		problems.push('compileOptions.generate is controlled by the harness and must not be set');
	}
	if (def.compileOptions?.filename !== undefined) {
		problems.push('compileOptions.filename is controlled by the harness and must not be set');
	}

	if (def.props !== undefined && (typeof def.props !== 'object' || def.props === null)) {
		problems.push('props must be an object');
	}

	for (const key of ['html', 'ssrHtml', 'head']) {
		if (def[key] !== undefined && typeof def[key] !== 'string') problems.push(`${key} must be a string`);
	}

	if (def.kind === 'compile-error') {
		if (!def.error || typeof def.error.code !== 'string') {
			problems.push('compile-error tests require error: { code: string }');
		}
	}

	if (def.kind === 'compile-warning') {
		if (!is_string_array(def.warnings) || def.warnings.length === 0) {
			problems.push('compile-warning tests require a non-empty warnings array');
		}
	} else if (def.warnings !== undefined && !is_string_array(def.warnings)) {
		problems.push('warnings must be an array of codes');
	}

	if (def.runtimeWarnings !== undefined) {
		const rw = def.runtimeWarnings;
		const ok =
			is_string_array(rw) ||
			(typeof rw === 'object' &&
				rw !== null &&
				Object.entries(rw).every(([k, v]) => MODES.includes(k) && is_string_array(v)));
		if (!ok) problems.push('runtimeWarnings must be an array of codes or an object { [mode]: codes[] }');
	}

	if (def.runtimeError !== undefined) {
		const re = def.runtimeError;
		const ok =
			typeof re === 'string' ||
			(typeof re === 'object' &&
				re !== null &&
				Object.entries(re).every(([k, v]) => MODES.includes(k) && typeof v === 'string'));
		if (!ok) problems.push('runtimeError must be a code string or an object { [mode]: code }');
	}

	for (const key of ['test', 'testServer']) {
		if (def[key] !== undefined && typeof def[key] !== 'function') problems.push(`${key} must be a function`);
	}

	if (def.level !== undefined && !LEVELS.includes(def.level)) {
		problems.push(`level must be one of ${LEVELS.join(', ')} (got ${JSON.stringify(def.level)})`);
	}

	if (def.isolate !== undefined && typeof def.isolate !== 'boolean') problems.push('isolate must be a boolean');

	if (def.timeout !== undefined && !(typeof def.timeout === 'number' && def.timeout > 0)) {
		problems.push('timeout must be a positive number');
	}

	return problems;
}

/**
 * Declares a conformance test. Returns the definition unchanged after validating its shape.
 * @template {TestDefinition} T
 * @param {T} def
 * @returns {T}
 */
export function defineTest(def) {
	const problems = validateTest(def);
	if (problems.length > 0) {
		const error = new Error(`Invalid test definition:\n  - ${problems.join('\n  - ')}`);
		error.name = 'TestDefinitionError';
		throw error;
	}
	return def;
}
