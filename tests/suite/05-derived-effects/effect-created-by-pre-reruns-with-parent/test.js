import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.rerun","effect.order.rounds"],
	description: "A $effect created by a $effect.pre is destroyed and re-created when the $effect.pre re-runs; it runs once per flush, with the values of the new run (ported from runtime-runes/effect-order-4)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [{ count: 0, doubled: 0 }, { count: 1, doubled: 2 }, { count: 2, doubled: 4 }]);
	}
});
