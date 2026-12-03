import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
/** An element with the given client size (jsdom does no layout). */
function sized(width, height, style = 'transform-origin: 0px 0px') {
	const node = el(style);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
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
		close(assert, module.flip(node, { from: rect(30, 40, 100, 100), to: rect(0, 0, 100, 100) }).duration, Math.sqrt(50) * 120, 'default duration');
		assert.equal(module.flip(node, { from: rect(30, 40, 100, 100), to: rect(0, 0, 100, 100) }, { duration: 5 }).duration, 5);
	},
});
