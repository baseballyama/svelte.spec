// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.object-identity', 'reactivity.equality.strict'],
	description: 'Writing the object a $state.raw source holds, even mutated, is not a change; another object is (model: eqWrite strictEq (.obj 1) (.obj 1))',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert, logs }) {
		const [same, other] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['run 1']);
		same.click();
		flushSync();
		assert.deepEqual(logs, ['run 1']);
		other.click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 3']);
	}
});
