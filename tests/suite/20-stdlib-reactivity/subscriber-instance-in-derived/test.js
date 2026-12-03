import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.stop', 'lib.reactivity.subscriber.start'],
	description: 'When a derived replaces an object whose getter calls a createSubscriber subscribe function, the each block reading it subscribes to the new object and the stop function of the old one is called exactly once, by the next microtask (in the server mode only the server-rendered HTML is compared; ported from runtime-runes/each-updates-9)',
	kind: 'runtime',
	html: '<button>+</button><span>1</span><span>2</span>',

	async test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['start 0']);
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, ['start 0', 'start 1', 'stop 0']);
	}
});
