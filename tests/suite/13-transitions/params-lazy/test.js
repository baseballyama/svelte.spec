import { defineTest } from '#harness';

// adapted from svelte/tests/runtime-runes/samples/transition-evaluation
export default defineTest({
	spec: ['transition.params.lazy', 'transition.fn.fresh'],
	description: 'The parameters expression is evaluated when a transition is requested, with the values of the flush that requests it, not when the element is created',
	kind: 'runtime',
	html: '<button>hide</button><button>show</button><div></div>',

	test({ target, assert, flushSync, logs }) {
		// a local intro does not play when its block is created
		assert.deepEqual(logs, []);
		const [hide, show] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['both 2']);
		show.click();
		flushSync();
		assert.deepEqual(logs, ['both 2', 'both 3']);
	}
});
