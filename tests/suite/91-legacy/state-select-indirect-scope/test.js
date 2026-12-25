import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.select-indirect'],
	description:
		'A mutation rooted at the binding of a select bind:value invalidates the bindings referenced in the attributes and in the content of the select; one that holds a primitive value is not invalidated by it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const select = target.querySelector('select');
		assert.deepEqual([select.title, target.querySelector('option').textContent], ['0', '0 0']);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([select.title, target.querySelector('option').textContent], ['1', '1 0']);
		assert.deepEqual(logs, []);
	}
});
