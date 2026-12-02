import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.errors'],
	description:
		'Dev mode: a throwing delegated handler does not prevent the handlers further out; the first error is reported by the listener and the second one later, in a microtask (the harness keeps Node microtasks, so an exception thrown in a microtask surfaces as an uncaught exception of the process rather than as an error event of the window)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'first_handler_error',
	async test({ target, assert, logs, window }) {
		/** @type {unknown[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const on_window = (e) => reported.push(['listener', e.error?.code]);
		/** @param {any} e */
		const on_process = (e) => reported.push(['later', e?.code]);
		window.addEventListener('error', on_window);
		globalThis.process?.on('uncaughtException', on_process);
		try {
			target.querySelector('button').click();
			assert.deepEqual(logs, ['first_handler_error', 'second_handler_error', 'outer']);
			assert.deepEqual(reported, [['listener', 'first_handler_error']]);
			await new Promise((resolve) => setTimeout(resolve, 0));
		} finally {
			window.removeEventListener('error', on_window);
			globalThis.process?.off('uncaughtException', on_process);
		}
		assert.deepEqual(reported, [
			['listener', 'first_handler_error'],
			['later', 'second_handler_error']
		]);
	}
});
