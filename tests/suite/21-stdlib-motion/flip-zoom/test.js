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
	spec: ["lib.animate.flip.zoom"],
	description: "flip divides the translation by the effective zoom (currentCSSZoom, or the product of the computed zoom of the element and its ancestors) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const zoomed = sized(100, 100, 'transform-origin: 0px 0px; zoom: 2');
		const a = module.flip(zoomed, { from: rect(40, 80, 100, 100), to: rect(0, 0, 100, 100) });
		assert.equal(decls(a.css(0, 1))[0][1], 'translate(20px, 40px) scale(1, 1)');
		const current = sized(100, 100);
		current.currentCSSZoom = 4;
		const b = module.flip(current, { from: rect(40, 80, 100, 100), to: rect(0, 0, 100, 100) });
		assert.equal(decls(b.css(0, 1))[0][1], 'translate(10px, 20px) scale(1, 1)');
	},
});
