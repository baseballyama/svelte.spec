import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored', 'async.ssr.script'],
	description: 'The component context is restored when a top-level await rejects and the script catches the exception, on the client and on the server',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>catch ok</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>catch ok</p>');
	}
});
