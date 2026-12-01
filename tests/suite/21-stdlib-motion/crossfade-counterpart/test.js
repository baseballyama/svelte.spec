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

export default defineTest({
	spec: ["lib.transition.crossfade.counterpart","lib.transition.crossfade.css"],
	description: "send and receive with the same key animate from the counterpart: translate(u * dx, u * dy) scale(t + (1 - t) * dw, ...), duration sqrt(d) * 30 (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const [send, receive] = module.crossfade({});
		const a = boxed(0, 0, 100, 50, 'opacity: 0.5');
		const b = boxed(30, 40, 50, 100, 'transform: rotate(2deg)');
		const sendA = send(a, { key: 'k' });
		const receiveB = receive(b, { key: 'k' });

		// a is sent: it animates from b (fromNode) to itself
		const ca = sendA({ direction: 'out' });
		assert.deepEqual(Object.keys(ca), ['delay', 'duration', 'easing', 'css']);
		assert.equal(ca.delay, 0);
		close(assert, ca.duration, Math.sqrt(50) * 30, 'duration');
		sameEasing(assert, ca.easing, module.easing.cubicOut, 'cubicOut');
		assert.deepEqual(decls(ca.css(0.5, 0.5)), [
			['opacity', String(0.5 * 0.5)],
			['transform-origin', 'top left'],
			['transform', 'translate(15px, 20px) scale(' + (0.5 + 0.5 * 0.5) + ', ' + (0.5 + 0.5 * 2) + ')']
		]);

		// b is received: it animates from a to itself
		const cb = receiveB({ direction: 'in' });
		assert.deepEqual(decls(cb.css(0.5, 0.5)), [
			['opacity', '0.5'],
			['transform-origin', 'top left'],
			['transform', 'rotate(2deg) translate(-15px, -20px) scale(' + (0.5 + 0.5 * 2) + ', ' + (0.5 + 0.5 * 0.5) + ')']
		]);

		// the entries have been consumed: a new receive with the key has no counterpart
		let fallbackCalls = 0;
		const [send2, receive2] = module.crossfade({ fallback: () => (fallbackCalls++, { duration: 1 }) });
		const s = send2(a, { key: 1 });
		const r = receive2(b, { key: 1 });
		s();
		r();
		assert.equal(fallbackCalls, 0);
		const r2 = receive2(b, { key: 1 });
		assert.deepEqual(r2(), { duration: 1 });
		assert.equal(fallbackCalls, 1);
	},
});
