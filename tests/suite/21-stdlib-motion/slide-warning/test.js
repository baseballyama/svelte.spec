import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
export default defineTest({
	spec: ["lib.transition.slide.warning","lib.transition.slide.warning-once"],
	description: "In development mode slide warns for inline, table and contents display, once per microtask (client only: the functions read computed styles of DOM elements)",
	compileOptions: {"dev":true},
	runtimeWarnings: ["transition_slide_display","transition_slide_display","transition_slide_display"],
	kind: "runtime",
	modes: ["client"],
	// test() inspects the warnings itself
	level: 'diagnostic',
	async test({ module, warnings, assert }) {
		module.slide(el('', 'span'));
		module.slide(el('', 'span'));
		assert.equal(warnings.length, 1);
		await Promise.resolve();
		module.slide(el('display: block'));
		module.slide(el('display: flex'));
		assert.equal(warnings.length, 1);
		await Promise.resolve();
		module.slide(el('display: table-cell'));
		assert.equal(warnings.length, 2);
		await Promise.resolve();
		module.slide(el('display: contents'));
		assert.equal(warnings.length, 3);
	},
});
