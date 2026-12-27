import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.await.context', 'context.get'],
	description:
		'getContext works in a declarator that follows, in the same declaration tag, a declarator without a rune whose initializer ends with an await',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>1 world</p>',

	async test({ target, assert, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1 world</p>');
	}
});
