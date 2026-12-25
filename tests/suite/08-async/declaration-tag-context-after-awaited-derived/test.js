import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.await.derived', 'context.get', 'decl.await.context'],
	description: 'getContext works in a declarator that follows an awaited $derived in the same declaration tag',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>1 world</p>',

	async test({ target, assert, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1 world</p>');
	}
});
