import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.owned-effects'],
	description: 'Effects created while a derived is evaluated belong to the derived and are destroyed when it is re-evaluated (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['effect 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'teardown 0', 'effect 1']);
	}
});
