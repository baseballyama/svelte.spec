import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.options'],
	description: 'A dispatcher called with null options throws a TypeError without calling the listeners when the event type has a listener; a primitive options value gives a non-bubbling, non-cancelable event',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true, [2, false, false], true]);
	}
});
