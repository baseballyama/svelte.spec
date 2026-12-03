import { defineTest } from '#harness';

/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
export default defineTest({
	spec: ["lib.transition.slide.unresolved"],
	description: "slide omits a dimension whose computed value is not a number (height: auto) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el('height: auto; padding-top: 4px');
		assert.equal(getComputedStyle(node).height, 'auto');
		const props = decls(module.slide(node).css(0.5, 0.5));
		assert.equal(props.find(([p]) => p === 'height'), undefined);
		assert.deepEqual(props.find(([p]) => p === 'padding-top'), ['padding-top', '2px']);
		assert.deepEqual(props[props.length - 1], ['min-height', '0']);
	},
});
