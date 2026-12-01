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
	spec: ["lib.animate.exports","lib.animate.flip.config","lib.animate.flip.duration"],
	description: "flip returns delay 0, cubicOut easing, duration sqrt(distance) * 120, a css function and no tick (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.equal(typeof module.flip, 'function');
		const node = sized(100, 50, 'transform-origin: 50px 25px');
		const config = module.flip(node, { from: rect(0, 0, 100, 50), to: rect(30, 40, 100, 50) });
		assert.deepEqual(Object.keys(config), ['delay', 'duration', 'easing', 'css']);
		assert.equal(config.delay, 0);
		close(assert, config.duration, Math.sqrt(50) * 120, 'duration');
		sameEasing(assert, config.easing, module.easing.cubicOut, 'cubicOut');
		assert.deepEqual(decls(config.css(0, 1)), [['transform', 'translate(-30px, -40px) scale(1, 1)']]);
		const same = module.flip(node, { from: rect(0, 0, 100, 50), to: rect(30, 40, 100, 50) }, undefined);
		assert.equal(same.delay, 0);
		const easing = (x) => x;
		const custom = module.flip(node, { from: rect(0, 0, 100, 50), to: rect(30, 40, 100, 50) }, { delay: 3, duration: 77, easing });
		assert.equal(custom.delay, 3);
		assert.equal(custom.duration, 77);
		assert.equal(custom.easing, easing);
	},
});
