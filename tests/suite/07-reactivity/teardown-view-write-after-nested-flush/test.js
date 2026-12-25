import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-view'],
	description: 'A user effect that writes a source again after its own flushSync() starts another batch: a teardown that runs later in the enclosing commit sees the value from before that batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['0 1']);
	}
});
