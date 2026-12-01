import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.errors'],
	description:
		'A falsy value (0, null) thrown by a delegated handler is reported like any other exception. The test throws an error with a known code once it has observed the reports, because the reported values carry no code',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_falsy_reported',
	async test({ target, assert, logs, window }) {
		/** @type {unknown[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const on_error = (e) => reported.push(e.error);
		window.addEventListener('error', on_error);
		try {
			target.querySelector('button').click();
			target.querySelector('span').click();
			await new Promise((resolve) => setTimeout(resolve, 0));
		} finally {
			window.removeEventListener('error', on_error);
		}
		assert.deepEqual(logs, ['inner', 'outer']);
		assert.deepEqual(reported, [0, null]);
		throw Object.assign(new Error('falsy values were reported'), { code: 'event_test_falsy_reported' });
	}
});
