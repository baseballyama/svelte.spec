import { defineTest } from '#harness';

/** An element with the given client size (jsdom does no layout). */
function sized(width, height) {
	const node = document.createElement('div');
	node.style.cssText = 'transform-origin: 0px 0px';
	document.body.append(node);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const rect = (left, top, width, height) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ["lib.animate.flip.config","lib.animate.flip.duration"],
	description: "flip takes a parameter's default only when it is undefined: delay, duration and easing given as null are used as given (client only: flip reads computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const config = module.flip(sized(10, 10), { from: rect(30, 40, 10, 10), to: rect(0, 0, 10, 10) }, { delay: null, duration: null, easing: null });
		assert.equal(config.delay, null, 'delay');
		assert.equal(config.duration, null, 'duration');
		assert.equal(config.easing, null, 'easing');
	},
});
