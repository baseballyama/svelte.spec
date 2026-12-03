// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['sec-setderivedvalue', 'reactivity.equality.strict'],
	description: 'A derived whose new value -0 is === to its value +0 keeps +0 (step 2 of SetDerivedValue), and the effect that reads it does not run again (model: zeroDer)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert, logs }) {
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['run false']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run false']);
		assert.htmlEqual(output.innerHTML, 'false');
	}
});
