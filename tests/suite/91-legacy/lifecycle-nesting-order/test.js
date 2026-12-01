import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.reactive-before', 'legacy.lifecycle.nesting'],
	description: 'Reactive statements run before beforeUpdate; a child runs its statements and callbacks inside the parent: parent $: and before, child $:, before, (mount,) after, then parent (mount,) after',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [
			['parent $:', 0],
			['parent before', 0],
			['child $:', 0],
			['child before', 0],
			'child mount',
			['child after', 0],
			'parent mount',
			['parent after', 0]
		]);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			['parent $:', 1],
			['parent before', 1],
			['child $:', 1],
			['child before', 1],
			['child after', 1],
			['parent after', 1]
		]);
	}
});
