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
	spec: ["lib.transition.fade.css","lib.transition.blur.css","lib.transition.fly.css","lib.transition.scale.css"],
	description: "Boundary values: an element with opacity 0 stays at 0; opacity: 1 keeps the computed opacity constant; scale with start 1 does not scale; endpoints t = 0 and t = 1 (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const hidden = module.fade(el('opacity: 0'));
		for (const t of [0, 0.5, 1]) assert.deepEqual(decls(hidden.css(t, 1 - t)), [['opacity', '0']]);
		const node = el('opacity: 0.6');
		const blur = module.blur(node, { opacity: 1 });
		const fly = module.fly(node, { opacity: 1 });
		const scale = module.scale(node, { opacity: 1, start: 1 });
		for (const t of [0, 0.3, 1]) {
			const u = 1 - t;
			assert.deepEqual(decls(blur.css(t, u))[0], ['opacity', '0.6'], 'blur at ' + t);
			assert.deepEqual(decls(fly.css(t, u))[1], ['opacity', '0.6'], 'fly at ' + t);
			assert.deepEqual(decls(scale.css(t, u)), [['transform', 'scale(1)'], ['opacity', '0.6']], 'scale at ' + t);
		}
		// endpoints of the default parameters
		const full = module.scale(el());
		assert.deepEqual(decls(full.css(0, 1)), [['transform', 'scale(0)'], ['opacity', '0']]);
		assert.deepEqual(decls(full.css(1, 0)), [['transform', 'scale(1)'], ['opacity', '1']]);
		const b = module.blur(el());
		assert.deepEqual(decls(b.css(0, 1)), [['opacity', '0'], ['filter', 'blur(5px)']]);
		assert.deepEqual(decls(b.css(1, 0)), [['opacity', '1'], ['filter', 'blur(0px)']]);
	},
});
