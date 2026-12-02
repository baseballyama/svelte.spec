import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.directive', 'legacy.on.component-once'],
	description: 'The once modifier is accepted on svelte:component and calls the listener at most once',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		assert.deepEqual(logs, ['ping']);
	}
});
