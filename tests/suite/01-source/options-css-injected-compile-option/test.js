import { defineTest } from '#harness';

export default defineTest({
spec: ['options.css.injected'],
	description: 'The css: "injected" compile option injects the styles',
	kind: 'runtime',
	compileOptions: { css: 'injected' },
	html: '<p>styled</p>',

	test({ target, assert, window }) {
		const p = target.querySelector('p');
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.match(head, /<style[^>]*>[^<]*color/);
	}
});
