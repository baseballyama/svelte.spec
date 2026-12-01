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

/** An element with the given client size (jsdom does no layout). */
function sized(width, height, style = 'transform-origin: 0px 0px') {
	const node = el(style);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const rect = (left, top, width, height) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ["lib.animate.flip.duration"],
	description: "flip calls a duration function with the length of the translation and uses a number as given (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = sized(100, 100);
		const lengths = [];
		const config = module.flip(node, { from: rect(30, 40, 100, 100), to: rect(0, 0, 100, 100) }, { duration: (d) => (lengths.push(d), d + 1) });
		assert.deepEqual(lengths, [50]);
		assert.equal(config.duration, 51);
		assert.equal(module.flip(node, { from: rect(30, 40, 100, 100), to: rect(0, 0, 100, 100) }).duration, Math.sqrt(50) * 120);
		assert.equal(module.flip(node, { from: rect(30, 40, 100, 100), to: rect(0, 0, 100, 100) }, { duration: 5 }).duration, 5);
	},
});
