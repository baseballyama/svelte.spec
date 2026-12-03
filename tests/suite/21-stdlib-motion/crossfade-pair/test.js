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
