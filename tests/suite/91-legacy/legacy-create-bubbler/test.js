import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-bubbler'],
	description: 'createBubbler returns a function that creates handlers forwarding an event to the component event listeners of that type',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['bubbled', 'click']]);
	}
});
