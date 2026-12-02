import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.nesting', 'legacy.lifecycle.order'],
	description: 'With several children in an each block, the parent beforeUpdate runs before those of the children and the parent after-callbacks run after those of all children, at initialization and on update (ported from runtime-legacy/lifecycle-render-order-for-children)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [
			'parent: beforeUpdate 0',
			'1: beforeUpdate 0',
			'2: beforeUpdate 0',
			'1: onMount 0',
			'1: afterUpdate 0',
			'2: onMount 0',
			'2: afterUpdate 0',
			'parent: onMount 0',
			'parent: afterUpdate 0'
		]);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			'parent: beforeUpdate 1',
			'1: beforeUpdate 1',
			'2: beforeUpdate 1',
			'1: afterUpdate 1',
			'2: afterUpdate 1',
			'parent: afterUpdate 1'
		]);
	}
});
