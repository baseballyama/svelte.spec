import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored', 'async.ssr.script'],
	description: 'Context set before the first top-level await of several nested components that each suspend is visible to their descendants, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>hello world</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>hello world</p>');
	}
});
