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
	spec: ["lib.animate.flip.translate"],
	description: "flip translates by the movement of the transform origin, scaled by client size / to size (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		// origin at 0 0: the translation is the movement of the top-left corner, scaled by 50/100
		const a = module.flip(sized(50, 25), { from: rect(10, 20, 200, 100), to: rect(0, 0, 100, 50) });
		assert.equal(decls(a.css(0, 1))[0][1], 'translate(5px, 10px) scale(2, 2)');
		// origin in the middle of the element: the centre moves from (110, 70) to (50, 25)
		const b = module.flip(sized(100, 50, 'transform-origin: 50px 25px'), { from: rect(10, 20, 200, 100), to: rect(0, 0, 100, 50) });
		assert.equal(decls(b.css(0, 1))[0][1], 'translate(60px, 45px) scale(2, 2)');
		assert.equal(decls(b.css(0.5, 0.5))[0][1], 'translate(30px, 22.5px) scale(1.5, 1.5)');
	},
});
