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
	spec: ["lib.transition.fade.css","lib.transition.computed-at-call"],
	description: "fade css is opacity t * o, with o the computed opacity read when fade is called (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el('opacity: 0.5');
		const config = module.fade(node);
		node.style.opacity = '1';
		assert.deepEqual(decls(config.css(0.5, 0.5)), [['opacity', String(0.5 * 0.5)]]);
		assert.deepEqual(decls(config.css(0, 1)), [['opacity', '0']]);
		assert.deepEqual(decls(config.css(1, 0)), [['opacity', '0.5']]);
		const plain = module.fade(el());
		assert.deepEqual(decls(plain.css(0.25, 0.75)), [['opacity', '0.25']]);
	},
});
