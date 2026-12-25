import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.transition.css-unit', 'sec-splitcssunit'],
	description: 'The exponent of a number in a String is read as part of the unit, and not that of a Number (client only: the functions read computed styles of DOM elements)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
		const node = document.createElement('div');
		document.body.append(node);
		const css = module.fly(node, { x: '1e3', y: 1e3 }).css(0.5, 0.5);
		assert.match(css.replace(/\s+/g, ''), /translate\(0\.5e3,500px\)/);
		node.remove();
	}
});
