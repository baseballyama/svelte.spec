import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.nullish', 'attr.class.server'],
	description:
		"class={''} and a spread empty class produce no class attribute on the client; the server may output an empty one",
	kind: 'runtime',
	test: ({ target, assert }) => {
		const divs = target.querySelectorAll('div');
		assert.equal(divs.length, 2);
		for (const div of divs) assert.equal(div.hasAttribute('class'), false);
	},
	testServer: ({ html, assert }) => {
		// whether an empty class attribute is output is implementation-defined (Annex E)
		const [a, b, ...rest] = html.match(/<div[^>]*>/g);
		assert.equal(rest.length, 0);
		for (const tag of [a, b]) assert.ok(/^<div(\s+class(=(""|''))?)?\s*>$/.test(tag));
	}
});
