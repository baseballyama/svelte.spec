import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.traversal-skips-clean-branches'],
	description: 'The traversal of a flush does not enter branches that contain no scheduled effect: a pre effect invalidated during the traversal inside such a branch runs in the next batch, after the user effects, while one outside any unvisited branch runs in the same traversal',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['A pre 1', 'direct pre 10', 'main effect 1', 'in branch pre 10']);
	}
});
