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
	spec: ["lib.transition.css-unit"],
	description: "SplitCssUnit edge inputs: 0, a leading decimal point, a negative number with white space, a number string alone, and a unit (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el();
		const transform = (params) => decls(module.fly(node, params).css(0.5, 0.5))[0][1];
		assert.equal(transform({ x: 0, y: '0' }), 'translate(0px, 0px)');
		assert.equal(transform({ x: '.5em', y: '  -3px  ' }), 'translate(0.25em, -1.5px)');
		assert.equal(transform({ x: '100%', y: 1e3 }), 'translate(50%, 500px)');
		const filter = (amount) => decls(module.blur(el(), { amount }).css(0.5, 0.5))[1][1];
		assert.equal(filter(0), 'blur(0px)');
		assert.equal(filter('4'), 'blur(2px)');
		assert.equal(filter('1.5rem'), 'blur(0.75rem)');
	},
});
