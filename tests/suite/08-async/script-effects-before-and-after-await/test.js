import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.effects-after-await', 'async.pending.effects-deferred'],
	description: 'Effects created before and after a top-level await both run, in creation order, once the component content is shown',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, tick, logs }) {
		assert.deepEqual(logs, []);
		await tick();
		assert.deepEqual(logs, ['before', 'after']);
	}
});
