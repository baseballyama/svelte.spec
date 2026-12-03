import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
/** An element whose getBoundingClientRect returns the given rectangle and counts its calls. */
function boxed(left, top, width, height, style = '') {
	const node = el(style);
	node.rectCalls = 0;
	node.getBoundingClientRect = () => (node.rectCalls++, { left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });
	return node;
}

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
