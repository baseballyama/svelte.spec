import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.script', 'async.script.suspend'],
	description: 'Server rendering waits for top-level await and async deriveds of the instance script; hydration reuses the result',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>ready readyready</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>ready readyready</p>');
	}
});
