import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.custom-property.not-prop', 'css.custom-property.wrapper'],
	description: 'A --x key of a spread object is not a custom property attribute: it is passed as a prop, and no wrapper element is rendered',
	kind: 'runtime',
	warnings: [],
	html: '<p>--x=red</p><p>--x=red</p>',

	test({ target, assert, window }) {
		assert.equal(target.querySelector('svelte-css-wrapper'), null);
		for (const p of target.querySelectorAll('p')) assert.equal(window.getComputedStyle(p).color, 'rgb(0, 0, 255)');
	}
});
