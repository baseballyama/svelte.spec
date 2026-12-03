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
/** An element with the given client size (jsdom does no layout). */
function sized(width, height, style = 'transform-origin: 0px 0px') {
	const node = el(style);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const rect = (left, top, width, height) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ["lib.animate.flip.css"],
	description: "flip css is a single transform declaration that keeps the base transform (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = sized(100, 100, 'transform-origin: 0px 0px; transform: rotate(10deg)');
		const config = module.flip(node, { from: rect(10, 0, 100, 100), to: rect(0, 0, 100, 100) });
		node.style.transform = 'none';
		assert.deepEqual(decls(config.css(0.5, 0.5)), [['transform', 'rotate(10deg) translate(5px, 0px) scale(1, 1)']]);
	},
});
