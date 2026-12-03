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
	spec: ["lib.transition.crossfade.fallback"],
	description: "Without a counterpart, the fallback is called with the node, the unmerged parameters and intro (false for send, true for receive) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const calls = [];
		const result = { duration: 3 };
		const [send, receive] = module.crossfade({
			delay: 9,
			fallback(node, params, intro) {
				calls.push([node, params, intro]);
				return result;
			}
		});
		const a = boxed(0, 0, 10, 10);
		const b = boxed(0, 0, 10, 10);
		const pa = { key: 'x' };
		const pb = { key: 'y' };
		assert.equal(send(a, pa)(), result);
		assert.equal(receive(b, pb)(), result);
		assert.equal(calls.length, 2);
		assert.equal(calls[0][0], a);
		assert.equal(calls[0][1], pa);
		assert.equal(calls[0][2], false);
		assert.equal(calls[1][0], b);
		assert.equal(calls[1][1], pb);
		assert.equal(calls[1][2], true);
		assert.equal('delay' in pa, false);
		// a's entry was removed by the fallback: a receive with key 'x' has no counterpart
		assert.equal(receive(b, { key: 'x' })(), result);
		assert.equal(calls.length, 3);
		assert.equal(a.rectCalls + b.rectCalls, 0);
	},
});
