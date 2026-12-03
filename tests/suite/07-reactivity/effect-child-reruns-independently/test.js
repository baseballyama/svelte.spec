import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.children', 'reactivity.effect.teardown-before-rerun'],
	description: 'A child effect has its own dependencies: a write that only the child read re-runs the child (after its teardown) and not the parent',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['parent 0', 'child 0', 'child teardown', 'child 1']);
	}
});
