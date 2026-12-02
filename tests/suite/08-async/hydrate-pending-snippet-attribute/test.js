import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.pending', 'async.ssr.pending', 'async.pending.initial'],
	description: 'A pending snippet passed as the pending attribute of a boundary is rendered on the server and while the content is pending on the client; after hydration the content replaces it',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<p>loading</p>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>data</p>');
	}
});
