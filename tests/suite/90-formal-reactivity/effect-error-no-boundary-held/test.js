// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary', 'reactivity.error.effect-no-boundary-ends-flush'],
	description: 'An exception of a template effect with no boundary propagates out of flushSync and ends the flush: the user effect does not run, nor in a later flush that has nothing to do with it (model: errScenario false, flush_error_held)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert, logs }) {
		const [t] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['user 0']);
		t.click();
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(logs, ['user 0']);
		flushSync();
		assert.deepEqual(logs, ['user 0']);
	}
});
