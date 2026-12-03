import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.invalidated-during-user-effects', 'batch.flushsync.nested', 'batch.inv.flush-completeness'],
	description: 'A flushSync() called by a user effect does not end the commit that runs it: a later user effect of the same batch whose dependency a following effect writes runs after the remaining user effects, and sees the updated DOM (ported from the svelte sample flush-sync-nested-view)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['read 0:0']);
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['write', 'tail', 'read 1:1']);
		assert.htmlEqual(target.innerHTML, '<button>go</button><span>1</span>');
	}
});
