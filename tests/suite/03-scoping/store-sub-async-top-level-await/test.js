import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.value', 'store.sub.server'],
	description: 'With experimental.async, a store subscription whose store is assigned after a top-level await reads that store, in the template and through a function',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>hello</p><p>hello</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>hello</p><p>hello</p>');
	}
});
