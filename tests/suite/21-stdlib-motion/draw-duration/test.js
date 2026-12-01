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

function path(style = 'stroke-linecap: butt', length = 100) {
	const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
	const node = document.createElementNS('http://www.w3.org/2000/svg', 'path');
	node.setAttribute('style', style);
	// jsdom has no SVG geometry: stub getTotalLength
	node.getTotalLength = () => length;
	svg.append(node);
	document.body.append(svg);
	return node;
}

export default defineTest({
	spec: ["lib.transition.draw.duration"],
	description: "draw duration: len / speed, duration(len), or duration as given (which takes precedence over speed) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.equal(module.draw(path(), { speed: 2 }).duration, 50);
		const lengths = [];
		assert.equal(module.draw(path(), { duration: (len) => (lengths.push(len), len * 3) }).duration, 300);
		assert.deepEqual(lengths, [100]);
		assert.equal(module.draw(path(), { duration: 123, speed: 2 }).duration, 123);
		assert.equal(module.draw(path(), { duration: (len) => len + 1, speed: 2 }).duration, 101);
	},
});
