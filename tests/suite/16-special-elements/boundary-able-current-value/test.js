import { defineTest } from '#harness';

const buttons = '<button>A off</button><button>A fail</button><button>B on</button><button>B fail</button>';

export default defineTest({
	spec: ['svelte-boundary.able'],
	description:
		'Whether a boundary is able to handle errors is decided by the current values of onerror and failed when the error reaches it: boundary A, whose only property onerror was a function and became null, no longer handles the error (the enclosing boundary does); boundary B, whose only property failed was null and became a snippet, handles it',
	kind: 'runtime',
	html: '<p>A 0</p><p>B 0</p>' + buttons,
	test({ target, flushSync, logs, assert }) {
		const [a_off, a_fail, b_on, b_fail] = target.querySelectorAll('button');
		a_off.click();
		flushSync();
		a_fail.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>A outer failed</p><p>B 0</p>' + buttons);
		assert.deepEqual(logs, ['A outer onerror']);

		b_on.click();
		flushSync();
		b_fail.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>A outer failed</p><p>B inner failed</p>' + buttons);
		assert.deepEqual(logs, ['A outer onerror']);
	}
});
