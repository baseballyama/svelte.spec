// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-boundary'],
	description: 'An exception of a template effect in the content of a boundary is taken by the boundary; flushSync does not throw, and the flush goes on: the user effect outside the boundary runs (model: errScenario true; the failed snippet is not modelled and not checked)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert, logs }) {
		assert.deepEqual(logs, ['user 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['user 0', 'user 1']);
	}
});
