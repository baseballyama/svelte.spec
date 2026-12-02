import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.modifiers'],
	description: 'Each handler returned by once keeps its own state; a handler used on two elements runs only once in total',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const buttons = target.querySelectorAll('button');
		for (const button of buttons) {
			button.click();
			button.click();
		}
		assert.deepEqual(logs, ['a', 'b', 'shared']);
	}
});
