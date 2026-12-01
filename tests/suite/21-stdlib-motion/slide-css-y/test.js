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
const BOX = "opacity: 0.5; height: 100px; padding-top: 10px; padding-bottom: 20px; margin-top: 4px; margin-bottom: 6px; border-style: solid; border-top-width: 2px; border-bottom-width: 8px";

export default defineTest({
	spec: ["lib.transition.slide.css","lib.transition.computed-at-call"],
	description: "slide css on the y axis: overflow, opacity, height, vertical paddings, margins and borders scaled by t, min-height 0 (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el(BOX);
		const config = module.slide(node);
		node.style.height = '1px';
		assert.deepEqual(decls(config.css(0.5, 0.5)), [
			['overflow', 'hidden'],
			['opacity', String(Math.min(0.5 * 20, 1) * 0.5)],
			['height', '50px'],
			['padding-top', '5px'],
			['padding-bottom', '10px'],
			['margin-top', '2px'],
			['margin-bottom', '3px'],
			['border-top-width', '1px'],
			['border-bottom-width', '4px'],
			['min-height', '0']
		]);
		assert.deepEqual(decls(config.css(0.025, 0.975)).slice(0, 3), [
			['overflow', 'hidden'],
			['opacity', String(Math.min(0.025 * 20, 1) * 0.5)],
			['height', 0.025 * 100 + 'px']
		]);
	},
});
