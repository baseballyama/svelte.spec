import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.nullish', 'attr.class.server'],
	description:
		"class={''} and a spread empty class produce no class attribute, on the client and on the server",
	kind: 'runtime',
	html: '<div></div><div></div>',
	test: ({ target, assert }) => {
		const divs = target.querySelectorAll('div');
		assert.equal(divs.length, 2);
		for (const div of divs) assert.equal(div.hasAttribute('class'), false);
	},
	testServer: ({ html, assert }) => {
		assert.doesNotMatch(html, /class/);
	}
});
