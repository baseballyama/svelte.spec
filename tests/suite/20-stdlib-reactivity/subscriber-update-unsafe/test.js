import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update-unsafe'],
	description: 'Calling update while a derived is evaluated throws, unless inside untrack, where it re-runs the readers of the subscriber (on the server createSubscriber never calls start, so only the initial render is compared)',
	kind: 'runtime',
	html: '<p>subscribed 1</p><output>init init</output><button>go</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [p] = target.querySelectorAll('p');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'unsafe ok');
		// the update made inside untrack re-ran the reader of the subscriber
		assert.htmlEqual(p.innerHTML, 'subscribed 2');
	}
});
