import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.update","reactivity.effect.invalidated-during-traversal"],
	description: "A $effect of a round can see a write that a $effect.pre made after the traversal has passed the DOM update of the written value, before that update is applied in the next round. Effects only run on the client",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['m 1, document 0']);
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
