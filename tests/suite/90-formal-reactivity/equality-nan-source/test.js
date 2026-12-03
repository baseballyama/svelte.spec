// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.nan', 'reactivity.equality.strict'],
	description: 'Writing NaN to a $state source whose value is NaN is a change: the effect that reads it runs again (model: eqWrite strictEq .nan .nan)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert, logs }) {
		assert.deepEqual(logs, ['run NaN']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run NaN', 'run NaN']);
	}
});
