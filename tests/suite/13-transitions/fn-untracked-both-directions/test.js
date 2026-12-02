import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/effect-tracking-transition
export default defineTest({
	spec: ['transition.fn.untracked'],
	description: '$effect.tracking() is false inside a transition function, for intros and for outros',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		btn.click();
		flushSync();
		assert.deepEqual(logs, ['both false', 'both false']);
	}
});
