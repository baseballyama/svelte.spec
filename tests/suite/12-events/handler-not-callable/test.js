import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.not-callable"],
	description: "A handler value that is not callable throws a TypeError when the event is dispatched, both for the initial String value and after the value changes to a number",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window, flushSync }) {
		const [button, change] = target.querySelectorAll('button');
		const reported = [];
		// Tag the reported TypeError with a code so that the harness can recognize it.
		/** @param {ErrorEvent} e */
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			button.click();
			assert.deepEqual(reported, ['TypeError']);
			change.click();
			flushSync();
			assert.deepEqual(reported, ['TypeError']);
			button.click();
			assert.deepEqual(reported, ['TypeError', 'TypeError']);
		} finally {
			window.removeEventListener('error', tag);
		}
	}
});
