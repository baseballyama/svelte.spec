import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.after-init'],
	description: 'With experimental async enabled, setContext called in an effect after initialization throws set_context_after_init (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>run</button><output></output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'set_context_after_init');
	}
});
