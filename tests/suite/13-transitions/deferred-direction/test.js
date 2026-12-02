import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-deferred-option-direction (and transition-js-option-direction)
export default defineTest({
	spec: ['transition.fn.deferred', 'transition.fn.arguments'],
	description: 'The direction passed to a transition function is in, out or both; the direction passed to its deferred configuration is in or out, never both',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [btn] = target.querySelectorAll('button');
		const out = /** @type {HTMLElement} */ (target.querySelector('#out'));
		const bothOut = /** @type {HTMLElement} */ (target.querySelector('#both-out'));
		btn.click();
		flushSync();
		const dirs = (/** @type {string} */ id) => /** @type {HTMLElement} */ (target.querySelector(id)).dataset.directions;
		assert.equal(dirs('#in'), 'in,in');
		assert.equal(dirs('#both-in'), 'both,in');
		assert.equal(out.dataset.directions, 'out,out');
		assert.equal(bothOut.dataset.directions, 'both,out');
	}
});
