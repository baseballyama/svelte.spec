import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.sequential', 'async.script.suspend', 'async.ssr.script'],
	description: 'The steps of an instance script run in order: an async derived declared after a top-level await starts only after that await has settled, even if it would settle sooner; on the client and on the server',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>a b</p>',

	async test({ assert, target, logs }) {
		await new Promise((r) => setTimeout(r, 30));
		assert.htmlEqual(target.innerHTML, '<p>a b</p>');
		assert.deepEqual(logs, ['sync', 'start a', 'end a', 'after a', 'start b', 'end b', 'after b']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['sync', 'start a', 'end a', 'after a', 'start b', 'end b', 'after b']);
	}
});
