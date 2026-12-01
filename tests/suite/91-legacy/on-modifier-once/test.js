import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.once'],
	description: 'The once modifier calls the handler at most once',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		assert.deepEqual(logs, ['clicked']);
	}
});
