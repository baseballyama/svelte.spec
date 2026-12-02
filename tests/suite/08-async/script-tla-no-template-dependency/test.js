import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'async.initial.root-waits'],
	description: 'A component whose instance script has a top-level await on which no template content depends is rendered once the script has completed, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>hello</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>hello</p>');
	}
});
