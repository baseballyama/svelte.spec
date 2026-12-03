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
	spec: ["lib.transition.blur.css","lib.transition.css-unit","lib.transition.computed-at-call"],
	description: "blur css: opacity o - od * u and filter base blur(u * amount unit) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const node = el('opacity: 0.8');
		const config = module.blur(node);
		node.style.opacity = '0.1';
		const o = 0.8;
		assert.deepEqual(decls(config.css(0.75, 0.25)), [
			['opacity', String(o - o * (1 - 0) * 0.25)],
			['filter', 'blur(' + 0.25 * 5 + 'px)']
		]);
		const withUnit = module.blur(el('opacity: 0.8'), { amount: '2rem', opacity: 0.5 });
		const od = o * (1 - 0.5);
		assert.deepEqual(decls(withUnit.css(0.5, 0.5)), [
			['opacity', String(o - od * 0.5)],
			['filter', 'blur(1rem)']
		]);
		const unitless = module.blur(el(), { amount: ' 8 ' });
		assert.deepEqual(decls(unitless.css(0.75, 0.25))[1], ['filter', 'blur(2px)']);
		const based = module.blur(el('filter: grayscale(1)'), { amount: 4 });
		assert.deepEqual(decls(based.css(0.5, 0.5))[1], ['filter', 'grayscale(1) blur(2px)']);
	},
});
