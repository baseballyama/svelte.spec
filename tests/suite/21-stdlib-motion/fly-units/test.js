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
	spec: ["lib.transition.css-unit","lib.transition.fly.css"],
	description: "fly x and y accept numbers (px), numeric strings (px) and strings with units (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el();
		const transform = (params) => decls(module.fly(node, params).css(0.5, 0.5))[0][1];
		assert.equal(transform({ x: '50%', y: '2em' }), 'translate(25%, 1em)');
		assert.equal(transform({ x: '10', y: ' 4vw ' }), 'translate(5px, 2vw)');
		assert.equal(transform({ x: -8, y: '-6.5rem' }), 'translate(-4px, -3.25rem)');
	},
});
