import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.not-callable"],
	description: "A handler value that is not callable throws a TypeError when the event is dispatched",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window }) {
		// Tag the reported TypeError with a code so that the harness can recognize it.
		/** @param {ErrorEvent} e */
		const tag = (e) => {
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			target.querySelector('button').click();
		} finally {
			window.removeEventListener('error', tag);
		}
	}
});
