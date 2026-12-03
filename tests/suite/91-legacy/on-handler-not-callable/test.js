import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element', 'legacy.on.handler-dynamic'],
	description: 'OnDirectiveHandler step 2: a handler value that is neither nullish nor callable (42) makes Call throw a TypeError when the event is dispatched; the error is reported and the next listener of the element is still called; a nullish value afterwards is ignored again (the TODO case of runtime-legacy/event-handler-dynamic-invalid; client and hydrate only: events are not dispatched in server rendering)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'legacy_test_type_error',
	test({ target, assert, flushSync, logs, window }) {
		const reported = [];
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'legacy_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			const button = target.querySelector('#target');
			button.click();
			assert.deepEqual(reported, []);
			assert.deepEqual(logs, ['other']);
			target.querySelector('#set').click();
			flushSync();
			button.click();
			assert.deepEqual(reported, ['TypeError']);
			assert.deepEqual(logs, ['other', 'other']);
			target.querySelector('#reset').click();
			flushSync();
			button.click();
			assert.deepEqual(reported, ['TypeError']);
			assert.deepEqual(logs, ['other', 'other', 'other']);
		} finally {
			window.removeEventListener('error', tag);
		}
	}
});
