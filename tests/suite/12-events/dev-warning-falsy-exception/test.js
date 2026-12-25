import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.dev-warning'],
	description:
		'In dev mode, a falsy value thrown by the evaluation of a handler expression is rethrown after the warning like any other exception. The test throws an error with a known code once it has observed the reports, because the reported values carry no code',
	kind: 'runtime',
	level: 'diagnostic',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	runtimeWarnings: ['event_handler_invalid', 'event_handler_invalid'],
	runtimeError: 'event_test_falsy_reported',
	async test({ target, assert, window, warnings }) {
		/** @type {unknown[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const on_error = (e) => reported.push(e.error);
		window.addEventListener('error', on_error);
		try {
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
			target.querySelector('i').dispatchEvent(new window.Event('ping'));
			await new Promise((resolve) => setTimeout(resolve, 0));
		} finally {
			window.removeEventListener('error', on_error);
		}
		assert.deepEqual(reported, [0, 0]);
		assert.deepEqual(warnings, ['event_handler_invalid', 'event_handler_invalid']);
		throw Object.assign(new Error('falsy values were reported'), { code: 'event_test_falsy_reported' });
	}
});
