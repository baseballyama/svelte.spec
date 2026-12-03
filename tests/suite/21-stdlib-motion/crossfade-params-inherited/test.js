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
	description: "crossfade copies only the own enumerable properties of its argument other than fallback (an inherited delay is ignored, an inherited fallback is used), while the parameters of send and receive are merged with their inherited enumerable properties (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const calls = [];
		const fallback = (node, params, intro) => (calls.push([node, params, intro]), { duration: 1 });
		// inherited delay and fallback, own duration
		const params = Object.create({ delay: 7, fallback }, { duration: { value: 20, enumerable: true } });
		const [send, receive] = module.crossfade(params);
		const a = boxed(0, 0, 10, 10);
		const b = boxed(30, 40, 10, 10);
		const ca = send(a, { key: 1 });
		const cb = receive(b, { key: 1 });
		const configA = ca();
		assert.equal(configA.delay, 0, 'the inherited delay of the crossfade parameters is ignored');
		assert.equal(configA.duration, 20, 'the own duration of the crossfade parameters is used');
		// parameters of send and receive: inherited enumerable properties are included
		const sendParams = Object.create({ duration: 5, delay: 3 }, { key: { value: 1, enumerable: true } });
		send(a, sendParams);
		const r = receive(b, { key: 1 });
		const configB = r();
		assert.equal(configB.duration, 20, 'the receive side does not see the send parameters');
		// b was consumed by the counterpart lookup above; record it again
		const s2 = send(a, sendParams);
		receive(b, { key: 1 });
		const configC = s2();
		assert.equal(configC.duration, 5, 'inherited duration of the send parameters');
		assert.equal(configC.delay, 3, 'inherited delay of the send parameters');
		// the inherited fallback is called when there is no counterpart
		const lone = boxed(0, 0, 1, 1);
		const loneParams = { key: 99 };
		assert.deepEqual(receive(lone, loneParams)(), { duration: 1 });
		assert.equal(calls.length, 1);
		assert.equal(calls[0][0], lone);
		assert.equal(calls[0][1], loneParams);
		assert.equal(calls[0][2], true);
	},
});
