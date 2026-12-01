import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.binding-order'],
	description: 'on:change directives around bind:checked run before and after the bound value is updated, in source order',
	kind: 'runtime',
	html: '<input type="checkbox" />',
	test({ target, assert, logs }) {
		target.querySelector('input').click();
		assert.deepEqual(logs, [
			['before', false],
			['after', true]
		]);
	}
});
