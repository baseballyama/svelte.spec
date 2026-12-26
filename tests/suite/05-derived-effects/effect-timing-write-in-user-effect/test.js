import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.update","effect.order.rounds.observed-write"],
	description: "A $effect sees the write of an earlier $effect of the same round before the DOM update of that write, which the next round applies; the DOM shows the value written before the flush. Effects only run on the client",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['m 1, document 5']);
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
