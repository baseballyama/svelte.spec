import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.siblings"],
	description: "Sibling effects run in creation order whatever the order of the writes, including an effect that depends on the source through a derived (ported from runtime-runes/effect-order and effect-order-2)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [{ a: 1 }, { b: 1 }, { d: 1 }, { a: 2 }, { b: 2 }, { d: 2 }]);
	}
});
