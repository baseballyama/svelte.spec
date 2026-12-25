import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.script', 'context.in-reaction', 'derived.component-context'],
	description: 'getContext called after an await in the expression of a $derived reads the context of the component',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>value 1</p>',

	async test({ target, assert, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>value 1</p>');
	}
});
