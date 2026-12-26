import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.timing","reactivity.effect.invalidated-during-traversal"],
	description: "A $effect.pre whose dependency a later $effect.pre writes runs in the next round, after the template updates and the $effect functions of the current round. Effects only run on the client",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['text 1', 'user 1', 'pre 1']);
	}
});
