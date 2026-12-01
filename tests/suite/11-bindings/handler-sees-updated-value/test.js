import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.handler-order-delegated'],
	description: 'An event attribute for the event a binding listens to observes the value already written by the binding',
	kind: 'runtime',

	test({ target, assert, logs }) {
		const [text, box] = target.querySelectorAll('input');
		text.value = 'a';
		text.dispatchEvent(new window.Event('input', { bubbles: true }));
		box.click();
		assert.deepEqual(logs, ['input a', 'change true']);
	}
});
