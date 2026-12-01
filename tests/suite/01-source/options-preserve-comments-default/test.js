import { defineTest } from '#harness';

export default defineTest({
spec: ['options.preserve-comments'],
	description: 'By default, template comments are not rendered',
	kind: 'runtime',
	html: '<div><p>a</p></div>',

	test({ target, assert }) {
		assert.ok(!target.innerHTML.includes('dropped'));
	},

	testServer({ html, assert }) {
		assert.ok(!html.includes('dropped'));
	}
});
