import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
export default defineTest({
	spec: ["lib.transition.fade.config"],
	description: "fade passes delay, duration and easing through (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const easing = (x) => x * x;
		const config = module.fade(el(), { delay: 10, duration: 20, easing });
		assert.equal(config.delay, 10);
		assert.equal(config.duration, 20);
		assert.equal(config.easing, easing);
	},
});
