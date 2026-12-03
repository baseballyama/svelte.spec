import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update-unsafe'],
	description: 'Calling the update function of createSubscriber while a derived is evaluated throws an error with code state_unsafe_mutation that escapes the update (no server mode: createSubscriber never calls start on the server, and the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><p>subscribed</p><output>idle</output>',

	// the error escapes the flush, so the harness reads its code with adapter.errorCode
	runtimeError: 'state_unsafe_mutation',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
