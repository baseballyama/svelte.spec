import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/dynamic-transition
export default defineTest({
	spec: ['transition.name.lazy'],
	description: 'A transition directive naming a $derived uses the function the derived has when each transition is requested; changing it while no transition is requested calls nothing',
	kind: 'runtime',
	html: '<button>show</button><button>swap</button>',

	test({ target, assert, flushSync, logs }) {
		const [show, swap] = target.querySelectorAll('button');
		show.click();
		flushSync();
		assert.deepEqual(logs, ['two']);
		swap.click();
		flushSync();
		assert.deepEqual(logs, ['two']);
		show.click();
		flushSync();
		assert.deepEqual(logs, ['two', 'one']);
	}
});
