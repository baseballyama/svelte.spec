import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.after-init'],
	description: 'With experimental async enabled, setContext called by a derived throws set_context_after_init (no server mode: the derived is first read after an event on the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>show</button><output></output>',

	// the error escapes the derived, so the harness reads its code with adapter.errorCode
	runtimeError: 'set_context_after_init',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
