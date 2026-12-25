import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.destroy', 'use.order.svelte-element'],
	description: 'The destroy and cleanup functions of a svelte:element are called before those of the elements inside it; those of an element inside a regular element are called first, also when that element was added later',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [inner, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['+dynamic 1', '+dynamic 2', '+p']);
		inner.click();
		flushSync();
		assert.equal(logs.at(-1), '+b');
		logs.length = 0;
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['-dynamic 1', '-dynamic 2', '-b', '-p']);
	}
});
