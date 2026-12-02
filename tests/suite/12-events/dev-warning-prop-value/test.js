import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.dev-warning', 'event.handler.not-callable'],
	description: 'Dev mode: a prop whose value is a number, used as a handler, emits event_handler_invalid and throws a TypeError at dispatch (adapted from runtime-runes/event-handler-component-invalid-warning)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	runtimeWarnings: ['event_handler_invalid'],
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
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError']);
	}
});
