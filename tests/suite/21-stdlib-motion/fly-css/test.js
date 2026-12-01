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
	spec: ["lib.transition.fly.css","lib.transition.computed-at-call"],
	description: "fly css: transform base translate((1 - t) * x, (1 - t) * y) and opacity o - od * u (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el('opacity: 1; transform: rotate(1deg)');
		const config = module.fly(node, { x: 100, y: -40, opacity: 0.5 });
		node.style.transform = 'none';
		const od = 1 * (1 - 0.5);
		assert.deepEqual(decls(config.css(0.25, 0.75)), [
			['transform', 'rotate(1deg) translate(' + 0.75 * 100 + 'px, ' + 0.75 * -40 + 'px)'],
			['opacity', String(1 - od * 0.75)]
		]);
		assert.deepEqual(decls(config.css(1, 0)), [
			['transform', 'rotate(1deg) translate(0px, 0px)'],
			['opacity', '1']
		]);
	},
});
