import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.handler-order-delegated'],
	description: 'A delegated change handler written before the binding, also on an element with a spread attribute, observes the value already assigned by bind:checked (from the Svelte test event-attribute-after-binding)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		a.click();
		flushSync();
		assert.equal(output.textContent, 'true true false false');
		b.click();
		flushSync();
		assert.equal(output.textContent, 'true true true true');
	}
});
