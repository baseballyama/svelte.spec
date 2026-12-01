import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
const T_SAMPLES = [0, 0.1, 0.25, 0.5, 0.7, 0.9, 1];
function sameEasing(assert, actual, expected, message) {
	assert.equal(typeof actual, 'function', message);
	for (const t of T_SAMPLES) close(assert, actual(t), expected(t), message + ' at ' + t);
}

export default defineTest({
	spec: ["lib.transition.slide.warning","lib.transition.slide.warning-once"],
	description: "In development mode slide warns for inline, table and contents display, once per microtask (client only: the functions read computed styles of DOM elements)",
	compileOptions: {"dev":true},
	runtimeWarnings: ["transition_slide_display","transition_slide_display","transition_slide_display"],
	kind: "runtime",
	modes: ["client"],
	async test({ module, warnings, assert }) {
		module.slide(el('', 'span'));
		module.slide(el('', 'span'));
		assert.equal(warnings.length, 1);
		await Promise.resolve();
		module.slide(el('display: block'));
		module.slide(el('display: flex'));
		assert.equal(warnings.length, 1);
		await Promise.resolve();
		module.slide(el('display: table-cell'));
		assert.equal(warnings.length, 2);
		await Promise.resolve();
		module.slide(el('display: contents'));
		assert.equal(warnings.length, 3);
	},
});
