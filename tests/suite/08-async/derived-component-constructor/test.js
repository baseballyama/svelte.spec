import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.value', 'async.script.suspend'],
	description: 'A component obtained from an async derived or a top-level await can be rendered as a dynamic component',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>Hi</p><p>Hi</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>Hi</p><p>Hi</p>');
	}
});
