import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update-unsafe'],
	description: 'Calling update while a derived is evaluated throws state_unsafe_mutation, unless inside untrack (on the server createSubscriber never calls start, so only the initial render is compared)',
	kind: 'runtime',
	html: '<p>subscribed</p><output>init init</output><button>go</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'unsafe ok');
	}
});
