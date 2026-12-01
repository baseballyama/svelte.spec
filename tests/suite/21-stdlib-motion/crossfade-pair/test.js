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
	spec: ["lib.transition.crossfade.pair"],
	description: "crossfade returns [send, receive]; each returns a deferred configuration without reading layout (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const pair = module.crossfade({});
		assert.ok(Array.isArray(pair));
		assert.equal(pair.length, 2);
		const [send, receive] = pair;
		const a = boxed(0, 0, 10, 10);
		const b = boxed(0, 0, 10, 10);
		const deferredA = send(a, { key: 1 });
		const deferredB = receive(b, { key: 1 });
		assert.equal(typeof deferredA, 'function');
		assert.equal(typeof deferredB, 'function');
		assert.equal(a.rectCalls + b.rectCalls, 0);
		// consume the entries
		deferredA();
		deferredB();
	},
});
