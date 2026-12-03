import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.handler-order-direct'],
	description: 'For an event that is not delegated, the handler of an event attribute observes the value already assigned by a binding on the same element, whatever their order in the start tag (reference defect: the handler runs first)',
	kind: 'runtime',

	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('details');
		a.open = true;
		a.dispatchEvent(new window.Event('toggle'));
		b.open = true;
		b.dispatchEvent(new window.Event('toggle'));
		assert.deepEqual(logs, ['a true', 'b true']);
	}
});
