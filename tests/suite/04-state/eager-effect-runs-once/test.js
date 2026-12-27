import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.once', 'state.eager.no-pending'],
	description: 'Without experimental.async too, an effect that reads the same state directly and with $state.eager runs once per change (isolated: the async mode of the runtime is shared by the tests of a process; no server mode: effects do not run)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	async test({ target, assert, tick, logs }) {
		await tick();
		assert.deepEqual(logs, ['0 0']);
		target.querySelector('button').click();
		await tick();
		await tick();
		assert.deepEqual(logs, ['0 0', '1 1']);
	}
});
