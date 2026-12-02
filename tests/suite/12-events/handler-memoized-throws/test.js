import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.memoized'],
	description: 'A handler expression containing a call that throws does not prevent the element from being created; the exception is thrown when the event is dispatched, and once the expression no longer throws its value is called. The thrown error carries no code; only an error reported during the first click is tagged, so evaluating the call when the element is created fails the test',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>x</button><button>fix</button>',
	runtimeError: { client: 'event_test_make_failed', hydrate: 'event_test_make_failed' },
	test({ target, assert, logs, flushSync, window }) {
		const [button, fix] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		const reported = [];
		/** @param {ErrorEvent} e */
		const tag = (e) => {
			reported.push(e.error?.fromMake === true);
			if (e.error?.fromMake) e.error.code = 'event_test_make_failed';
		};
		window.addEventListener('error', tag);
		let thrown;
		try {
			button.click();
		} catch (e) {
			// an implementation may also propagate the exception out of click()
			thrown = e;
			if (thrown?.fromMake) thrown.code = 'event_test_make_failed';
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.ok(reported.includes(true) || thrown?.fromMake, 'the exception of make() is thrown at dispatch');
		fix.click();
		flushSync();
		button.click();
		assert.deepEqual(logs.at(-1), 'handler');
		assert.deepEqual(logs[0], ['make', true]);
		if (thrown) throw thrown;
	}
});
