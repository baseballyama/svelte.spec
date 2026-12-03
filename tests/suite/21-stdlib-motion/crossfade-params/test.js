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
	spec: ["lib.transition.crossfade.params"],
	description: "Parameters of send/receive override those of crossfade; a duration function is called with the distance (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const easing = (x) => x;
		const [send, receive] = module.crossfade({ delay: 5, duration: 100, easing });
		const a = boxed(0, 0, 10, 10);
		const b = boxed(30, 40, 10, 10);
		const distances = [];
		const sa = send(a, { key: 1, duration: (d) => (distances.push(d), d * 2) });
		const rb = receive(b, { key: 1, delay: 7 });
		const ca = sa();
		assert.equal(ca.delay, 5);
		assert.equal(ca.duration, 100);
		assert.deepEqual(distances, [50]);
		assert.equal(ca.easing, easing);
		const cb = rb();
		assert.equal(cb.delay, 7);
		assert.equal(cb.duration, 100);
		assert.equal(cb.easing, easing);
	},
});
