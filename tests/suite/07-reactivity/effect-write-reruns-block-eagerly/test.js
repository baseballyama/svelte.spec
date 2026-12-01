import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.eager-block'],
	description: 'When a user effect writes the condition of an {#if}, the block re-runs right after that effect: user effects in the branch it deselects do not run again, later user effects still run, and the branch is torn down when the new batch commits',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['A 1', 'C 1 span=1', 'B teardown 1 show=true w=1']);
		assert.equal(target.querySelector('span'), null);
	}
});
