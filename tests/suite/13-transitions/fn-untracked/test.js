import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.untracked'],
	description: 'Transition functions and parameters are evaluated untracked: $effect.tracking() is false and their reads create no dependencies',
	kind: 'runtime',
	html: '<button>toggle</button><button>count</button>',

	test({ target, assert, flushSync, logs }) {
		const [toggle, count] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['params false 0', 'fn false 0']);

		count.click();
		flushSync();
		assert.deepEqual(logs, ['params false 0', 'fn false 0']);
	}
});
