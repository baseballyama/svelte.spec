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
	description: "Without a counterpart, a fallback that is given but falsy (null, false, 0, the empty string) is returned unchanged by the deferred configuration (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		for (const fallback of [null, false, 0, '']) {
			const [send, receive] = module.crossfade({ fallback });
			assert.equal(send(boxed(0, 0, 1, 1), { key: 1 })(), fallback, 'send, fallback ' + String(fallback));
			assert.equal(receive(boxed(0, 0, 1, 1), { key: 2 })(), fallback, 'receive, fallback ' + String(fallback));
		}
	},
});
