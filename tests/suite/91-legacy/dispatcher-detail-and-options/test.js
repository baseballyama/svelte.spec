import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch', 'legacy.dispatcher.options'],
	description: 'A dispatcher without detail gives a null detail; bubbles is read from the options; a non-object options value gives a non-bubbling, non-cancelable event',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [[null, false, false], [null, true, false], [0, false, false]]);
	}
});
