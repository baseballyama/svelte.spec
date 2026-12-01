import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.nullish', 'attr.class.server'],
	description: "class={''} produces no class attribute (expected to fail in server mode on the reference, which renders class=\"\")",
	kind: 'runtime',
	html: '<div></div>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').hasAttribute('class'), false);
	},
	testServer: ({ html, assert }) => {
		assert.ok(!html.includes('class'));
	}
});
