// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.invalidated-during-traversal', 'reactivity.set.self-invalidation', 'batch.cascade'],
	description: 'A pre effect that increments the state it reads runs again in a later batch of the same flush, after the user effects of each batch (model: repeatPre from count = 3, then count = 0: pre, user, pre, user, pre, user, pre)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert, logs }) {
		assert.deepEqual(logs, ['user 3']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['user 3', 'user 1', 'user 2', 'user 3']);
	}
});
