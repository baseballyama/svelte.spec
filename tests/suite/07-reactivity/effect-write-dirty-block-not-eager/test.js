import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.eager-block', 'reactivity.effect.invalidated-during-traversal'],
	description: 'A block effect that a pre effect has made dirty after the traversal visited it does not re-run right after a user effect that writes its condition: the user effects of the branch still run, and the branch is removed in the next batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['writer 1', 'child teardown', 'child 1', 'child teardown']);
		assert.equal(target.querySelector('p'), null);
	}
});
