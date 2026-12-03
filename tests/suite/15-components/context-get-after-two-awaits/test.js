import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.get', 'async.script.context-restored'],
	description: 'getContext after two top-level awaits of the instance script reads the context of the ancestors, in every mode (the restoration of the context after an await is required by async.script.context-restored, owned by 08-async; this test covers the context.get side)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>one two value</p>',

	async test({ target, assert, tick }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(target.innerHTML, '<p>one two value</p>');
	}
});
