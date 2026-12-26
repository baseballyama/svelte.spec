import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.nullish-object'],
	description: 'When an object of the member chain of bind:this is undefined at the mount, reading the bound value does not throw, but the assignment of the element throws a TypeError (server mode is excluded: bind:this is not evaluated there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, logs }) {
		assert.deepEqual(logs, ['TypeError']);
	}
});
