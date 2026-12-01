import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.dev-warning', 'event.handler.not-callable'],
	description:
		'Dev mode: event_handler_invalid is emitted when the evaluation of the handler expression throws (the exception is then rethrown), when the value is a non-callable String or number, for a non-delegated type, and on svelte:window; each dispatch then reports a TypeError',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	runtimeWarnings: [
		'event_handler_invalid',
		'event_handler_invalid',
		'event_handler_invalid',
		'event_handler_invalid',
		'event_handler_invalid'
	],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window, warnings }) {
		/** @type {string[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			for (const id of ['a', 'b', 'c']) {
				target.querySelector('#' + id).click();
				assert.equal(warnings.length, reported.length, id);
			}
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
			window.dispatchEvent(new window.Event('ping'));
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError', 'TypeError', 'TypeError', 'TypeError', 'TypeError']);
	}
});
