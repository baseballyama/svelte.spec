import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.not-callable'],
	description: 'A spread event handler that is not callable throws a TypeError on dispatch, for a managed listener and for a delegated handler',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window }) {
		/** @type {string[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
			target.querySelector('button').click();
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError', 'TypeError']);
	}
});
