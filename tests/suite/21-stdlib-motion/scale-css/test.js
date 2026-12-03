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
	spec: ["lib.transition.scale.css","lib.transition.computed-at-call"],
	description: "scale css: transform base scale(1 - (1 - start) * u) and opacity o - od * u (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el('opacity: 0.8; transform: scale(2)');
		const config = module.scale(node, { start: 0.5, opacity: 0.25 });
		node.style.cssText = '';
		const od = 0.8 * (1 - 0.25);
		assert.deepEqual(decls(config.css(0.5, 0.5)), [
			['transform', 'scale(2) scale(' + (1 - 0.5 * 0.5) + ')'],
			['opacity', String(0.8 - od * 0.5)]
		]);
	},
});
