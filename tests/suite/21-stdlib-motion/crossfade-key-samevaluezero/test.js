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

/** An element whose getBoundingClientRect returns the given rectangle and counts its calls. */
function boxed(left, top, width, height, style = '') {
	const node = el(style);
	node.rectCalls = 0;
	node.getBoundingClientRect = () => (node.rectCalls++, { left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });
	return node;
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
function sized(width, height, style = 'transform-origin: 0px 0px') {
	const node = el(style);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const rect = (left, top, width, height) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ["lib.transition.crossfade.counterpart","lib.transition.crossfade.pair"],
	description: "crossfade keys are compared with SameValueZero: NaN matches NaN, 0 matches -0, objects match only themselves, and a string key does not match a number key (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		let fallbacks = 0;
		const [send, receive] = module.crossfade({ fallback: () => (fallbacks++, { duration: 1 }) });
		const pairs = (k1, k2) => {
			const a = boxed(0, 0, 10, 10);
			const b = boxed(20, 0, 10, 10);
			const s = send(a, { key: k1 });
			const r = receive(b, { key: k2 });
			const cs = s();
			const cr = r();
			return [cs, cr];
		};
		const before = () => fallbacks;
		let n = before();
		let [cs] = pairs(NaN, NaN);
		assert.equal(typeof cs.css, 'function', 'NaN matches NaN');
		assert.equal(fallbacks, n);
		[cs] = pairs(0, -0);
		assert.equal(typeof cs.css, 'function', '0 matches -0');
		assert.equal(fallbacks, n);
		const key = {};
		[cs] = pairs(key, key);
		assert.equal(typeof cs.css, 'function', 'same object');
		assert.equal(fallbacks, n);
		[cs] = pairs({}, {});
		assert.deepEqual(cs, { duration: 1 }, 'different objects');
		assert.equal(fallbacks, n + 2);
		n = fallbacks;
		[cs] = pairs('1', 1);
		assert.deepEqual(cs, { duration: 1 }, 'string and number');
		assert.equal(fallbacks, n + 2);
	},
});
