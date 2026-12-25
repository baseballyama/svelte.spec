import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.no-pending', 'reactivity.inv.no-spurious-reruns', 'state.eager.once'],
	description: 'An effect that reads the same state directly and with $state.eager runs once per change when no batch is pending',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		assert.deepEqual(logs, ['0 0']);
		target.querySelector('button').click();
		await tick();
		await tick();
		assert.deepEqual(logs, ['0 0', '1 1']);
	}
});
