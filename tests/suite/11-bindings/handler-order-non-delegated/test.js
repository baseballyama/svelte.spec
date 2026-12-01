import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.handler-order-direct'],
	description: 'For an event that is not delegated, the listener of an event attribute runs before the listener of a binding on the same element, whatever their order in the start tag, and observes the previous bound value',
	kind: 'runtime',

	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('details');
		a.open = true;
		a.dispatchEvent(new window.Event('toggle'));
		b.open = true;
		b.dispatchEvent(new window.Event('toggle'));
		assert.deepEqual(logs, ['a false', 'b false']);
	}
});
