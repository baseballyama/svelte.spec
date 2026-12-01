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
const BOX = "opacity: 0.5; width: 100px; padding-left: 10px; padding-right: 20px; margin-left: 4px; margin-right: 6px; border-style: solid; border-left-width: 2px; border-right-width: 8px";

export default defineTest({
	spec: ["lib.transition.slide.axis-x"],
	description: "slide with axis x (or any axis other than y) uses width, left and right, and min-width (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const expected = [
			['overflow', 'hidden'],
			['opacity', '0.5'],
			['width', '50px'],
			['padding-left', '5px'],
			['padding-right', '10px'],
			['margin-left', '2px'],
			['margin-right', '3px'],
			['border-left-width', '1px'],
			['border-right-width', '4px'],
			['min-width', '0']
		];
		assert.deepEqual(decls(module.slide(el(BOX), { axis: 'x' }).css(0.5, 0.5)), expected);
		assert.deepEqual(decls(module.slide(el(BOX), { axis: 'z' }).css(0.5, 0.5)), expected);
	},
});
