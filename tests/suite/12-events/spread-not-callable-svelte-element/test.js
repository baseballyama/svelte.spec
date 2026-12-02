import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.not-callable', 'event.svelte-element'],
	description: 'A non-callable event attribute value of a svelte:element throws a TypeError at dispatch, for a delegated and a non-delegated type',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window }) {
		const reported = [];
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			target.querySelector('button').click();
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError', 'TypeError']);
	}
});
