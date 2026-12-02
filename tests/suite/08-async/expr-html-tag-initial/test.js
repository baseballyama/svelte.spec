import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.ssr.await-render', 'async.hydrate.resolved'],
	description: 'An html tag whose expression awaits is rendered with the fulfilled HTML on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div><b>this should work</b></div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div><b>this should work</b></div>');
	}
});
