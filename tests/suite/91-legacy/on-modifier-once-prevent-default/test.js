import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.order', 'legacy.on.modifier.once'],
	description: 'once is applied outside the other modifiers: after the first event, preventDefault is no longer called either',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const a = target.querySelector('a');
		a.click();
		a.click();
		assert.deepEqual(logs, [true, false]);
	}
});
