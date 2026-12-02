import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.static-empty', 'attr.class.server'],
	description:
		'An empty class String produces no class attribute on the server, whatever the form of the value: a static empty value with a spread attribute, chunks known at compile time, and an expression with or without a spread attribute',
	kind: 'runtime',
	html: '<div></div><div></div><div></div><div></div>',
	test: ({ target, assert }) => {
		for (const div of target.querySelectorAll('div')) assert.equal(div.hasAttribute('class'), false);
	},
	testServer: ({ html, assert }) => {
		assert.doesNotMatch(html, /class/);
	}
});
