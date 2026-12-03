// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['sec-invokeerrorboundary', 'sec-destroyeffectchildren', 'reactivity.error.effect-boundary', 'reactivity.error.effect-no-boundary'],
	description: 'The boundary takes the first exception of an effect under an $effect.root in its content and destroys the content; the root survives with a null parent, so the next exception of the effect reaches no boundary and propagates out of flushSync (model: detached)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['run 0']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'run 1']);
		button.click();
		assert.throws(() => flushSync(), /boom2/);
		assert.deepEqual(logs, ['run 0', 'run 1', 'run 2']);
	}
});
