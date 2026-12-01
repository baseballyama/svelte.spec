import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-bubbler'],
	description: 'A bubbler handler returns true when there is no listener (even for a prevented event), and otherwise calls the listeners with the exports object as this and returns whether the event was not prevented',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['no listener', true], ['this', 'child'], ['listener', false]]);
	}
});
