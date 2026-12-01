import { defineTest } from '#harness';

export default defineTest({
spec: ['options.css.injected'],
	description: 'With css="injected", the component adds its styles to the document and server rendering puts them in the head',
	kind: 'runtime',
	html: '<p>styled</p>',

	test({ target, assert, window }) {
		const p = target.querySelector('p');
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.match(head, /<style[^>]*>[^<]*color/);
	}
});
