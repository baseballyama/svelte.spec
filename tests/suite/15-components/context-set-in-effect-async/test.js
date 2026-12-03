import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.after-init'],
	description: 'With experimental async enabled, setContext called in an effect after initialization throws set_context_after_init (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	// the exception ends the flush, and the reference keeps the batch of that flush (case 1 of the NOTE on batches left in the list, spec/07-reactivity/06-scheduling.md)
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>run</button><output></output>',

	// the error escapes the effect, so the harness reads its code with adapter.errorCode
	runtimeError: 'set_context_after_init',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
