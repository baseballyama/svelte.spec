import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component-once'],
	description: 'The once modifier on a component event listener calls it at most once',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const b = target.querySelector('button');
		b.click();
		b.click();
		assert.deepEqual(logs, ['ping']);
	}
});
