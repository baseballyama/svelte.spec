import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
export default defineTest({
	spec: ["lib.transition.slide.warning"],
	description: "In production mode slide does not warn for inline display (client only: the functions read computed styles of DOM elements)",
	compileOptions: {"dev":false},
	runtimeWarnings: [],
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const config = module.slide(el('', 'span'));
		assert.equal(typeof config.css, 'function');
	},
});
