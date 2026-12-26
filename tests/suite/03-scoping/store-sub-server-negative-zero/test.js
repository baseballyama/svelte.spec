import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.server'],
	description: 'During server rendering, a store subscription returns the most recent value also when it is equal by SafeEquals to the one before it',
	kind: 'ssr',
	html: '<p>-Infinity</p>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['s: subscribe', Infinity, 's: set 0', -Infinity, 's: unsubscribe']);
	}
});
