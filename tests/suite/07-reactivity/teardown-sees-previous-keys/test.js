import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values', 'effect.teardown.values'],
	description: 'A teardown called by a flush sees the keys that a state proxy had before the writes of the batch, with Object.keys and with `in`, also for properties that nothing had read before (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['y,z true false']);
	}
});
