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
function sized(width, height, style = 'transform-origin: 0px 0px') {
	const node = el(style);
	Object.defineProperty(node, 'clientWidth', { value: width });
	Object.defineProperty(node, 'clientHeight', { value: height });
	return node;
}
const rect = (left, top, width, height) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ["lib.animate.flip.duration","lib.animate.flip.translate","lib.animate.flip.scale"],
	description: "flip with identical from and to rectangles: no translation, scale 1, and the default duration function gives 0 (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = sized(40, 20);
		const lengths = [];
		const config = module.flip(node, { from: rect(5, 5, 40, 20), to: rect(5, 5, 40, 20) });
		assert.equal(config.duration, 0);
		assert.deepEqual(decls(config.css(0, 1)), [['transform', 'translate(0px, 0px) scale(1, 1)']]);
		assert.deepEqual(decls(config.css(1, 0)), [['transform', 'translate(0px, 0px) scale(1, 1)']]);
		module.flip(node, { from: rect(5, 5, 40, 20), to: rect(5, 5, 40, 20) }, { duration: (d) => (lengths.push(d), 10) });
		assert.deepEqual(lengths, [0]);
		// a pure size change: no translation with the origin at the top left corner
		const grow = module.flip(node, { from: rect(0, 0, 20, 10), to: rect(0, 0, 40, 20) });
		assert.equal(grow.duration, 0);
		assert.deepEqual(decls(grow.css(0, 1)), [['transform', 'translate(0px, 0px) scale(0.5, 0.5)']]);
	},
});
