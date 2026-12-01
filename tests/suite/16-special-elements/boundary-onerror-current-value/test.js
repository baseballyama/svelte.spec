import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror'],
	description: 'The current value of the onerror attribute is used when the error is handled',
	kind: 'runtime',
	html: '<p>0</p><button>swap</button><button>fail</button>',
	test({ target, flushSync, logs, assert }) {
		const [swap, fail] = target.querySelectorAll('button');
		swap.click();
		flushSync();
		fail.click();
		flushSync();
		assert.deepEqual(logs, ['second']);
	}
});
