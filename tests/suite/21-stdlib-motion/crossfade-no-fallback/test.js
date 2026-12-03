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
	spec: ["lib.transition.crossfade.no-fallback"],
	description: "Without a counterpart and without fallback the deferred configuration returns undefined (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const [send, receive] = module.crossfade({});
		assert.equal(send(boxed(0, 0, 1, 1), { key: 1 })(), undefined);
		assert.equal(receive(boxed(0, 0, 1, 1), { key: 2 })(), undefined);
	},
});
