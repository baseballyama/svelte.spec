import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.managed-boundary', 'event.delegate.errors'],
	description:
		'When a delegated handler of a descendant throws while the delegated handlers run on behalf of a bubble-phase managed listener (on() of an ancestor section), the exception propagates out of that listener (step 1.a of AddManagedListener), so the handler of the managed listener is not called and the error is reported once; the delegated handler of the outer ancestor still runs when the event reaches the delegation root',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_button_error',
	test({ target, assert, logs, window }) {
		/** @type {unknown[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const on_error = (e) => reported.push(e.error?.code);
		window.addEventListener('error', on_error);
		try {
			target.querySelector('button').click();
		} finally {
			window.removeEventListener('error', on_error);
		}
		assert.deepEqual(logs, ['button onclick', 'div onclick']);
		assert.deepEqual(reported, ['event_test_button_error']);
	}
});
