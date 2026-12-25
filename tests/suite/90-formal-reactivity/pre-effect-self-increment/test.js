// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'batch.cascade'],
	description: 'A pre effect that increments the state it reads is scheduled at the end of its run and runs again before the user effects (model: repeatPre from count = 3, then count = 0: pre four times, then user)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert, logs }) {
		assert.deepEqual(logs, ['user 3']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['user 3', 'user 3']);
	}
});
