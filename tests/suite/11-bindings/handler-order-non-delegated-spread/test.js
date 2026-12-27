import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.handler-order-direct', 'event.attach.after-bindings'],
	description:
		'The handler of an event attribute for an event that is not delegated observes the value that the binding assigned, on an element with a spread attribute (client and hydrate: events are client behaviors)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		const details = target.querySelector('details');
		details.open = true;
		details.dispatchEvent(new window.Event('toggle'));
		assert.equal(logs.at(-1), true);
	}
});
