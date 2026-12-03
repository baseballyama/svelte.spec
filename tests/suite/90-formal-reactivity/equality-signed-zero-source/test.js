// Derived from the Lean model of the reactivity machine (formal/lean/SvelteReactivity,
// Examples.lean, Annex D.1): the expected values are what the model computes for this program.
import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.signed-zero', 'reactivity.equality.strict'],
	description: 'Writing -0 to a $state source whose value is +0 is not a change: nothing runs again and the source keeps +0 (model: eqWrite strictEq .posZero .negZero)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'false 1');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'false 1');
	}
});
