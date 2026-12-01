import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.reactive', 'async.effect-pending.root'],
	description: '$effect.pending() can be read in an effect, and outside any svelte:boundary it counts the pending work of the root (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['pending 0']);

		increment.click();
		await tick();
		assert.deepEqual(logs, ['pending 0', 'pending 1']);

		shift.click();
		await tick();
		assert.deepEqual(logs, ['pending 0', 'pending 1', 'pending 0']);
	}
});
