import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root', 'effect.root.server'],
	description: 'A $effect.root at the top level of a Svelte module runs its function when the module is evaluated; its $effect runs and re-runs without an explicit flush (in a microtask). On the server, the function is not called',
	kind: 'runtime',
	async test({ module, assert, logs }) {
		for (let i = 0; i < 5; i++) await Promise.resolve();
		assert.deepEqual(logs, ['root', 'effect 0']);
		module.inc();
		assert.deepEqual(logs, ['root', 'effect 0']);
		for (let i = 0; i < 5; i++) await Promise.resolve();
		assert.deepEqual(logs, ['root', 'effect 0', 'teardown 0', 'effect 1']);
		module.stop();
		assert.deepEqual(logs, ['root', 'effect 0', 'teardown 0', 'effect 1', 'teardown 1']);
	},
	testServer({ module, assert, logs }) {
		assert.deepEqual(logs, []);
		assert.equal(module.stop(), undefined);
	}
});
